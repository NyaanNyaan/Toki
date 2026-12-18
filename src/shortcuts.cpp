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
        if (!left) return miss();
        // A short mate closes a side branch. At each attacking node
        // try it ONCE for all checks together. If that fails, every
        // resulting defending node needs at least one rejoin.
        auto known = e.at_limit(key,h,turn,score(left),1,1);
        if (known.mate() || (turn==Attack && !known.nomate() && e.can(b,turn,score(left),0)))
            return {left,-1,{}};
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
        // One escape refutes a proposed rejoin. In deeper searches
        // postpone hard replies until we have tried the cheap ones.
        // Keep every unresolved move for a final unrestricted pass.
        int count = list.size;
        for (int allowance : {4096,131072,0}) {
            if (allowance && (turn==Attack || limit<23 || count==1 || left<8)) continue;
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

    bool improve(Result& out, int& at, int& rejoin, bool repeat) {
        for (int i=0; i<main.length; ++i) {
            int remaining = main.length-i;
            bool suffix = remaining<=limit;
            if (suffix && !repeat) break;
            if (!suffix && side(i)!=Attack) continue;
            at = i+1;
            e.budget.mark("shortcut",at,main.pv[i]);
            Board b = positions[i].b;
            // limited_line already tested direct mates on the first
            // pass. A replacement can introduce entirely new positions,
            // even inside the previously solved tail.
            int cap = score(std::min(remaining,limit));
            if (repeat && e.can(b,side(i),cap,0)) {
                int value = e.optimal(b,side(i),cap);
                if (value>=score(remaining,main.surplus)) break;
                Result tail;
                e.exact_line(b,side(i),value,tail);
                out.pv.assign(main.pv.begin(),main.pv.begin()+i);
                out.pv.insert(out.pv.end(),tail.pv.begin(),tail.pv.end());
                out.surplus = tail.surplus;
                out.length = int(out.pv.size());
                return true;
            }
            if (suffix) continue;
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

void Solver::Impl::optimize_variations(const Board& pos, Side first, int limit, Analysis& result) {
    bool repeat = false;
    while (result.line.length>limit) {
        Result update;
        int at = 0, to = 0;
        Shortcuts pass(*this,pos,first,result.line,limit);
        if (!pass.improve(update,at,to,repeat)) break;
        if (score(update.length,update.surplus)>=score(result.line.length,result.line.surplus))
            throw Stop{"non-improving variation"};
        result.changes.push_back({at,to,result.line.length,update.length});
        result.line = std::move(update);
        result.first_unproved = std::min(at,result.first_unproved);
        // Rebuild targets and test the new PV from the root. Only real
        // mate bounds survive. Each substitution strictly improves the score.
        repeat = true;
    }
    if (result.line.length<=limit) {
        Board root = pos;
        int cap = score(result.line.length);
        if (!can(root,first,cap,0)) return;
        Result exact;
        exact_line(root,first,optimal(root,first,cap),exact);
        result.line = std::move(exact);
        result.first_unproved = 0;
        result.exact = true;
        result.limited = false;
    }
}
}  // namespace tsume
