#include "engine.hpp"

namespace tsume {
using namespace search;

// A local game for ONE candidate line. A terminal is either a real mate
// or a later position of that line. It has the cost of the remaining
// suffix. For a saving of two plies, starting at i and using d moves,
// the first rejoin must be at or beyond i+d+2. No result incorporating
// such a target may be stored as a normal DFPN or minimax result.
struct Solver::Impl::Shortcuts {
    Impl& e;
    const int limit;
    const Side first;
    const Result& main;
    struct Position {
        Board b;
        int prev;
    };
    std::vector<Position> positions;
    std::array<int,8192> buckets{};
    // At the same position a failed test dominates one with less time
    // to reach an even later target. Reset whenever the main line changes.
    struct Failure {
        Key key;
        Hand hand;
        std::uint16_t depth, needed;
    };
    std::vector<Failure> fail;
    std::vector<MoveList> lists;
    std::vector<std::vector<std::uint16_t>> goals;
    struct Route {
        int cost = Infinity, target = -1;
        std::vector<Move> reverse;
        explicit operator bool() const { return cost!=Infinity; }
    };
    Side side(int i) const { return i%2 ? other(first) : first; }

    Shortcuts(Impl& engine, Board root, Side turn, const Result& line, int depth)
        : e(engine), limit(depth), first(turn), main(line), fail(1u<<18), lists(depth+1),
          goals(depth+1) {
        positions.reserve(line.length+1);
        for (int i=0; i<=line.length; ++i) {
            auto& head = buckets[root.key % buckets.size()];
            positions.push_back({root,head});
            goals[limit].push_back(i);
            head = i+1;
            if (i<line.length) root.play(side(i),line.pv[i]);
        }
    }
    int match(const Board& b, Side turn) const {
        for (int p=buckets[b.key % buckets.size()]; p; p=positions[p-1].prev)
            if (side(p-1)==turn && same_position(b,positions[p-1].b)) return p-1;
        return -1;
    }
    // Optimistic lower bound on the moves of EACH side. Moving the king
    // cannot also create a non-king piece on a missing square or make a
    // drop. Captures and drops each change just one count in one's hand.
    static bool possible(const Board& b, const Board& goal, Side s, int moves) {
        int steps = distance(b.king[s],goal.king[s]);
        moves -= steps;
        if (moves<0) return false;
        if (b.hand[s]!=goal.hand[s]) {
            Hand common = hand_min(b.hand[s],goal.hand[s]);
            Hand from = b.hand[s]-common, to = goal.hand[s]-common;
            int drops = number(from,Pawn)+nonpawn_count(from);
            if (drops>moves || drops+number(to,Pawn)+nonpawn_count(to)>moves+steps)
                return false;
        }
        auto missing = (goal.side[s] & ~bit(goal.king[s])) & ~b.side[s];
        return count(missing)<=moves;
    }
    bool reachable(const Board& b, Side turn, int left, int needed) {
        auto& next = goals[left];
        next.clear();
        for (int j : goals[left+1]) {
            int d = std::min(left,j-needed);
            if ((d&1)!=(side(j)!=turn)) --d;
            if (d<=0) continue;
            const auto& goal = positions[j].b;
            if (possible(b,goal,Attack,(d+(turn==Attack))/2) &&
                possible(b,goal,Defend,(d+(turn==Defend))/2)) next.push_back(j);
        }
        return !next.empty();
    }
    Route force(Board& b, Side turn, int left, int needed) {
        e.budget.visit(limit-left,&b);
        int j = match(b,turn);
        if (j>=0) return j>=needed ? Route{main.length-j,j,{}} : Route{};
        auto key = position_key(b.key,turn);
        auto h = b.hand[Attack];
        auto& memo = fail[Bounds::index(key,h) % fail.size()];
        if (memo.key==key && memo.hand==h && memo.depth>=left && memo.needed<=needed) return {};
        if (e.history.banned(key,h)) return {};
        auto miss = [&]() {
            memo = {key,h,std::uint16_t(left),std::uint16_t(needed)};
            return Route{};
        };
        // A short mate closes a side branch. At each attacking node
        // try it ONCE for all checks together. If that fails, every
        // resulting defending node needs at least one rejoin.
        auto known = e.at_limit(key,h,turn,score(left),1,1);
        if (known.mate() || ((turn==Attack || !left) && !known.nomate() && e.can(b,turn,score(left),0)))
            return {left,-1,{}};
        if (!left) return miss();
        if (known.nomate() && int(known.len)>Infinity) return miss();
        if (!reachable(b,turn,left,needed)) return miss();

        auto& list = lists[left];
        e.window_moves(b,turn,list);
        if (!list.size) return miss();
        if (known.best) {
            auto first = std::find_if(list.begin(),list.end(),[&](Move m) { return m.code==known.best; });
            if (first!=list.end()) std::iter_swap(list.begin(),first);
        }
        Route worst;
        // One escape refutes a proposed rejoin. Defer hard replies,
        // keeping every unresolved move for the unrestricted pass.
        // In short windows only probe the first set of replies. Deeper
        // retries can cost more than completing the branch directly.
        int count = list.size;
        std::array<int,3> passes{4096,131072,0};
        if (limit<23) passes = {left==limit-1 ? CheckScout/2 : 0,0,0};
        for (int allowance : passes) {
            if (allowance && (turn==Attack || count==1 || left<8)) continue;
            int pending = 0;
            for (int i=0; i<count; ++i) {
                auto m = list.moves[i];
                Board child = b;
                child.play(turn,m);
                Route branch;
                auto test = [&] { branch = force(child,other(turn),left-1,needed+1); };
                if (!allowance) test();
                else if (!e.try_nodes(allowance,test)) {
                    list.moves[pending++] = m;
                    continue;
                }
                if (!branch) {
                    if (turn==Attack) continue;
                    return miss();
                }
                ++branch.cost;
                if (branch.target>=0) branch.reverse.push_back(m);
                if (turn==Attack) return branch;
                if (!worst || branch.cost>worst.cost) worst = std::move(branch);
            }
            if (!pending) break;
            count = pending;
        }
        return turn==Attack ? miss() : worst;
    }

    // Work towards the root. A shortcut only changes the strategy
    // at its starting position. Its new suffix becomes a leaf on the
    // next pass, with the same verification as any other proved line.
    bool improve(Result& out, int& at, int& rejoin, int last) {
        for (int i=std::min(last,main.length-limit-1); i>=0; --i) {
            if (side(i)!=Attack) continue;
            at = i+1;
            e.budget.mark("shortcut",at,main.pv[i]);
            Board b = positions[i].b;
            auto& moves = lists[limit];
            e.window_moves(b,Attack,moves);
            for (Move m : moves) {
                if (m==main.pv[i]) continue;
                e.budget.progress.branch = m;
                b.play(Attack,m);
                auto route = force(b,Defend,limit-1,i+3);
                b.undo(Attack,m);
                if (!route || route.target<0) continue;
                out.pv.assign(main.pv.begin(),main.pv.begin()+i);
                out.pv.push_back(m);
                out.pv.insert(out.pv.end(),route.reverse.rbegin(),route.reverse.rend());
                out.pv.insert(out.pv.end(),main.pv.begin()+route.target,main.pv.end());
                out.surplus = main.surplus;
                out.length = int(out.pv.size());
                rejoin = route.target;
                return true;
            }
        }
        return false;
    }
};

// Minimise the existing winning strategy from its leaves. At an attack
// we can replace the chosen check by a proved shorter strategy. At a
// defence we must take the maximum again, including previously skipped
// replies whose upper bounds now exceed the incumbent.
struct Solver::Impl::Limited {
    Impl& e;
    const Cursor& tree;
    const int cap;
    std::span<const Move> displayed;
    int extra = 2'000'000, group_budget = 2'000'000;
    struct Entry {
        int node = 0;
        Hand hand = 0;
        int high = Infinity;
        Bits ignored = 0;
    };
    std::vector<Entry> memo;
    struct Plan { Board start; Result tail; };
    std::vector<Plan> plans;

    Limited(Impl& engine, const Cursor& cursor, int limit)
        : e(engine), tree(cursor), cap(score(limit)), memo(1u<<16) {}

    // A cutoff returns an upper bound only. A selected line also has
    // a witness at every ply, stored in reverse order for cheap appends.
    struct Step { Move move; Key key; Hand hand; };
    struct Line {
        int value;
        int unproved = 0;
        int fixed = 0;
        std::vector<Step> path{};
        void append(const Board& b, Side s, Move m) {
            Key key = position_key(b.key,s);
            Hand h = b.hand[Attack];
            // A different continuation in the proof graph may return
            // to this very position. Adopt its whole winning strategy.
            auto old = std::find_if(path.begin(),path.end(),[&](auto x) {
                return x.key==key && x.hand==h;
            });
            if (old!=path.end()) {
                path.erase(old+1,path.end());
                value = score(int(path.size()),value%2!=0);
                fixed = std::min(fixed,int(path.size()));
                unproved = 1;
            } else {
                path.push_back({m,key,h});
                value += 2;
                if (unproved) ++unproved;
            }
        }
    };

    static Line follow(Board b, Side side, const Result& r) {
        Line line{score(r.length,r.surplus)};
        line.path.reserve(r.pv.size());
        for (Move m : r.pv) {
            line.path.push_back({m,position_key(b.key,side),b.hand[Attack]});
            b.play(side,m);
            side = other(side);
        }
        std::reverse(line.path.begin(),line.path.end());
        return line;
    }

    Line exact(Board b, Side side, int upper, int cutoff) {
        if (upper<=cutoff) return {upper};
        if (cutoff>=0 && e.can(b,side,cutoff,0)) return {cutoff};
        // optimal() assumes a proved upper bound. Check it in the
        // ordinary game even after a rejoin or a cycle was removed.
        if (!e.can(b,side,upper,0)) throw Stop{"inconsistent proof bounds"};
        int v = e.optimal(b,side,upper);
        Result tail;
        e.exact_line(b,side,v,tail);
        return follow(b,side,tail);
    }

    template<class Work> bool compare(int& remaining, int allowance, Work work) {
        if (!remaining) return false;
        auto start = e.budget.stats.nodes;
        bool done = e.try_nodes(std::min(remaining,allowance),work);
        remaining -= int(std::min<std::uint64_t>(remaining,e.budget.stats.nodes-start));
        return done;
    }

    // After a flight or closer block, a single test at the parent can
    // cover all remaining drops, even those with different destinations.
    // It proves only an upper bound. Keep the witness and its original
    // proof status. If this stalls, save the individual comparison budget
    // and go back to examining one square at a time.
    bool replies_within(const Board& b, int upper) {
        if (upper<=cap || !group_budget) return false;
        bool fits = false;
        int allowance = upper<=score(48) ? CheckScout/2 : group_budget;
        if (!compare(group_budget,allowance,[&] {
            Board trial = b;
            fits = e.can(trial,Defend,upper,0);
        })) {
            group_budget = 0;
            return false;
        }
        return fits;
    }

    // Several possible blocks may have to be compared with the same
    // king flight or closer block. Refine that earlier reply once, from
    // the leaf. Only the child and its suffix have proved upper bounds.
    // The parent may still have a stronger defence.
    void prepare_reply(Board b, const Line& best) {
        if (!extra || best.value<=cap || best.value>score(48)) return;
        b.play(Defend,best.path.back().move);
        Result tail;
        std::vector<int> upper;
        int value = best.value;
        for (auto i=best.path.rbegin()+1; i!=best.path.rend(); ++i) {
            value -= 2;
            upper.push_back(value);
            tail.pv.push_back(i->move);
        }
        tail.length = int(tail.pv.size());
        tail.surplus = best.value%2!=0;
        struct Reset { bool& flag; bool old; ~Reset() { flag = old; } }
            reset{e.direct_window,e.direct_window};
        e.direct_window = false;
        compare(extra,2*CheckScout,[&] {
            e.refine_path(b,Attack,std::move(tail),std::move(upper),-2,0,nullptr);
        });
    }

    // The incumbent is only a ceiling. futile() proves the necessary
    // lower bound on the OTHER replies before discounting a block.
    bool ignore(const Board& b, Move m, int high, int best, Bits& ignored) {
        bool square = false;
        bool omit = false;
        int ceiling = std::min(high,std::max(best,cap));
        if (ceiling>cap) {
            bool done = compare(extra,CheckScout/2,[&] {
                Board trial = b;
                omit = e.futile(trial,m,ceiling,square);
            });
            if (!done) omit = false;
        }
        if (!omit) {
            Board trial = b;
            auto test = [&] { omit = e.futile(trial,m,std::min(cap,high),square); };
            // If the leading reply already exceeds the local window,
            // avoid spending a full second search on each square. Keep
            // unresolved blocks. A winning block must still pass the
            // full comparison before we can claim an exact score.
            if (ceiling<=cap) test();
            else if (!e.try_nodes(2048,test)) omit = false;
        }
        if (omit && square) ignored |= bit(m.to());
        return omit;
    }

    bool rivals_fail(const Board& b, Move chosen, int value) {
        auto& moves = e.frame(0).moves();
        e.window_moves(b,Attack,moves);
        for (Move m : moves) {
            if (m==chosen) continue;
            Key k = position_key(b.key_after(Attack,m),Defend);
            if (!e.at_limit(k,b.hand_after(Attack,m),Defend,value-3,1,1).nomate()) return false;
        }
        return true;
    }

    Line visit(const Board& b, Side side, int id, int ply, int high, int cutoff,
               int divergence = 0, Move branch = {}) {
        if (high<=cutoff) return {high};
        if (high<=0) return {ending(b)};
        // A different defence may lead much deeper than the current PV.
        // Keep reporting the move where we left that line.
        const int focus = divergence ? divergence : ply+1;
        e.budget.mark("direct",focus,{},branch);
        e.budget.visit(ply,&b);
        Hand hand = b.hand[Attack];
        auto& old = memo[(unsigned(id)*2654435761u+hand)&(memo.size()-1)];
        // A proof node fixes board and turn, but not the actual hands.
        bool hit = old.node==id && old.hand==hand;
        if (hit && old.high<=cutoff) return {old.high};
        Bits ignored = hit ? old.ignored : 0;
        const int prior = hit ? old.high : Infinity;
        auto keep = [&](Line r) {
            old = {id,hand,std::min(prior,r.value),ignored};
            return r;
        };
        // An upper bound alone is enough to discard a losing reply.
        // Keep the physical strategy for every unresolved long line.
        const Key key = position_key(b.key,side);
        if (cutoff>=1 && e.at_limit(key,hand,side,cutoff,1,1).mate()) return keep({cutoff});
        if (prior<=cap) high = std::min(high,prior);
        const auto& known = e.bounds.get(key,e.window_hand(hand));
        if (known.matches(key,e.window_hand(hand)) && known.high<=cap)
            high = std::min<int>(high,known.high);
        if (high<=cap) return keep(exact(b,side,high,cutoff));
        if (side==Attack) {
            for (auto i=plans.rbegin(); i!=plans.rend(); ++i) {
                if (!same_position(b,i->start)) continue;
                auto& tail = i->tail;
                // A very short rejoin can tie a direct mate that was
                // proved for length alone. Recompute its surplus below.
                int v = score(tail.length,tail.surplus && score(tail.length)>cap);
                if (v>high) break;
                if (v<=cutoff) return {v};
                if (v<=cap) return keep(exact(b,side,v,cutoff));
                auto r = follow(b,side,tail);
                r.unproved = 1;
                r.fixed = tail.length;
                return keep(std::move(r));
            }
        }
        auto branches = tree.branches(b,side,id,ply);
        if (branches.empty()) throw Stop{"missing proof edge"};
        const bool attack = side==Attack;
        bool tested = false;
        // A cheap short mate cuts off an entire subtree. Keep any
        // completed bounds on a local stop and descend normally.
        if (attack) {
            Board trial = b;
            bool fits = false;
            const int scout = nonpawn_count(hand)>=4 ? 3*CheckScout : CheckScout;
            tested = e.try_nodes(!ply ? scout : 2048,[&] {
                fits = e.can(trial,side,cap,0);
            });
            if (tested && fits) return keep(exact(b,side,cap,cutoff));
        } else {
            // Start with real resistance. Nearer blocks also bound
            // the cost of a neutral capture on a more distant square.
            int king = b.king[Defend];
            auto group = [&](Move m) { return m.is_drop() ? distance(m.to(),king) : 0; };
            std::stable_sort(branches.begin(),branches.end(),[&](auto x, auto y) {
                int a = group(x.move), c = group(y.move);
                return a!=c ? a<c : x.upper>y.upper;
            });
        }

        // First ask whether any reply exceeds the local window. The
        // shorter responses cannot compete with such a reply. If all
        // fit, exact() below compares the position once, including
        // the surplus, instead of minimising every short variation.
        const int local = cap-2*int(bool((cap/2)&1)!=attack);
        Line best{std::max(cutoff,local)};
        Bits tried = 0;
        bool effective = false, prepared = false;
        for (auto [m,child,upper] : branches) {
            if (upper+2<=best.value || (m.is_drop() && (ignored & bit(m.to())))) continue;
            if (!attack && e.longer_reply(b,m)) continue;
            bool block = !attack && (m.is_drop() || b.lone_interposition(m));
            Board q = b;
            q.play(side,m);
            if (block) {
                e.budget.mark("direct",focus,{},branch ? branch : m);
                if (best.value>=3) {
                    Board trial = q;
                    bool fits = false;
                    if (e.try_nodes(2048,[&] {
                        fits = e.can(trial,Attack,std::min(cap,best.value-2),0);
                    }) && fits) continue;
                }
                if (!prepared && !best.path.empty()) {
                    if (replies_within(b,best.value)) break;
                    prepare_reply(b,best);
                    prepared = true;
                }
                // Only an adjacent drop can also qualify by a short
                // recapture specific to the piece that was dropped.
                if (!m.is_drop() || !(tried & bit(m.to())) || distance(m.to(),b.king[Defend])==1) {
                    if (m.is_drop()) tried |= bit(m.to());
                    if (ignore(b,m,high,best.value,ignored)) continue;
                }
            }
            const bool follows = !divergence && ply<int(displayed.size()) && displayed[ply]==m;
            auto line = visit(q,other(side),child,ply+1,upper,best.value-2,
                              follows ? 0 : focus,follows ? Move{} : branch ? branch : m);
            if (line.value+2<=best.value) continue;
            line.append(b,side,m);
            if (line.value<=best.value) continue;
            effective = !block;
            prepared = false;
            best = std::move(line);
        }
        if (best.value<=cutoff) return keep({cutoff});
        e.budget.mark("direct",focus,{},branch);
        if (best.value<=cap) return keep(exact(b,side,best.value,cutoff));
        if (attack && !tested) {
            Board q = b;
            if (e.can(q,side,cap,0)) return keep(exact(b,side,cap,cutoff));
        }
        if (!attack && !effective) {
            Board q = b;
            if (e.can(q,side,cap,0)) return keep(exact(b,side,cap,cutoff));
            // The longest physical reply may itself be an interposition.
            // It must count under the rules, and the defence must rule
            // out even a one-point improvement (including surplus).
            bool real = false;
            if (best.unproved || !compare(extra,65'536,[&] {
                Board trial = b;
                real = !e.can(trial,Defend,best.value-1,0) &&
                       !e.futile(trial,best.path.back().move,best.value);
            }) || !real) best.unproved = 1;
        } else if (attack && !rivals_fail(b,best.path.back().move,best.value)) {
            best.unproved = 1;
        } else if (!attack && best.unproved && branches.size()>1) {
            best.unproved = 1;
        }
        if (!best.unproved) e.store_exact(b,side,best.value,best.path.back().move.code);
        return keep(std::move(best));
    }
};

void Solver::Impl::reduce_strategy(const Board& start, Side first, int limit, const Cursor& cursor,
                                   Analysis& result) {
    if (!cursor.proof) throw Stop{"missing proof"};
    Limited scan(*this,cursor,limit);
    int high = cursor.upper_bound(cursor.id,first,start.hand[Attack],start.hand[Defend],0);
    int before = 0, at = 0, to = 0;
    for (;;) {
        scan.displayed = result.line.pv;
        auto best = scan.visit(start,first,cursor.id,0,high,-2);
        if (length(best.value)!=int(best.path.size())) throw Stop{"inconsistent variation"};
        Result line;
        line.length = int(best.path.size());
        line.surplus = best.value%2!=0;
        line.pv.reserve(best.path.size());
        for (auto i=best.path.rbegin(); i!=best.path.rend(); ++i) line.pv.push_back(i->move);
        if (before && line.length<before)
            result.changes.push_back({at,to,before,line.length});
        result.line = std::move(line);
        result.first_unproved = best.unproved;
        result.exact = !best.unproved;
        result.limited = !result.exact;
        if (result.exact || result.line.length<=limit) break;
        Result update;
        struct Reset { bool& flag; bool old; ~Reset() { flag = old; } }
            restore{direct_window,direct_window};
        direct_window = true;
        Shortcuts pass(*this,start,first,result.line,limit);
        if (!pass.improve(update,at,to,result.line.length-best.fixed)) break;
        if (update.length>=result.line.length) throw Stop{"non-improving variation"};
        before = result.line.length;
        Board anchor = pass.positions[at-1].b;
        update.pv.erase(update.pv.begin(),update.pv.begin()+at-1);
        update.length -= at-1;
        scan.plans.push_back({anchor,std::move(update)});
    }
}
}  // namespace tsume
