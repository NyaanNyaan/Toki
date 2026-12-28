#include "engine.hpp"
#include "diagrams.hpp"

namespace tsume {
using namespace search;

Value Solver::Checks::hint(const Board& b, Side turn, int left) const {
    return find(position_key(b.key,turn),b.hand[Attack],left,false);
}

// Rebuild a finite winning strategy from DFPN. The attacker's choice is
// fixed at each vertex, but *every* legal evasion is checked. Timestamps
// and estimates from unfinished searches are never used as proof edges.
//
// With the same board and more attacking material, some defences disappear.
// A scalar longest reply from the weaker position need not even be legal.
// After checking the graph bottom-up, query it for the actual defending
// hand. Each answer also tells us the minimum hand the line requires.
// This avoids enumerating permutations of repeated drops and captures.
struct Solver::Impl::Proof {
    struct Edge { Move move; int child; };
    struct Way {
        Hand need, available;
        int child, prev;
        std::uint16_t len, move;
    };
    struct Node {
        Key key;
        Hand hand;
        // The lookup chains are dead after expand(). Use their space
        // for the greatest defending hand needed anywhere below.
        union { int prev; Hand demand; };
        int offset;
        std::uint16_t width, height;
        // Repair never uses the longest-line cache. With a fixed
        // prefix mark every subtree that could return to a banned
        // board, irrespective of the hand used to build this node.
        union { int seen; bool touches_prefix; };
        std::int16_t rating = -1;
        std::uint16_t pick = 0;
    };
    static_assert(MaxMoves <= UINT16_MAX && MaxPly*4 <= INT16_MAX);
    static_assert(sizeof(Node)==32);
    struct Capacity { std::size_t nodes, edges, ways; };
    static Capacity capacity(std::size_t hash_bytes) {
        if (hash_bytes>(512u<<20)) return {1u<<20,1u<<22,1u<<21};
        return {1u<<22,1u<<23,1u<<23};
    }
    static bool rate_length(int plies) { return plies>=24 && plies<192; }
    bool rate_paths = false;
    bool sparse = false;
    Impl* compare = nullptr;
    Impl& engine;
    const Capacity limit;
    int top[65536]{};
    std::vector<Node> nodes;
    std::vector<Way> ways;
    std::vector<Edge> edges;
    Archive* keep_checks = nullptr;
    const History* prefix = nullptr;
    const Checks* replay = nullptr;
    explicit Proof(Impl& e) : engine(e), limit(capacity(e.table.maximum*sizeof(Bucket))) {}

    // Prefer a route which can use up the entire attacking hand.
    // Surplus material inherited from a weaker proof cannot disappear
    // while following the same checks. Discount long tails after a
    // blocking drop, especially one far from the king. The resulting
    // priority is used only to choose a guide, never as a score bound.
    void rate(Node& n, const Board& b, Side turn) {
        if (!n.width && !n.hand) n.rating = 0;
        for (int i=0; i<n.width; ++i) {
            auto [m,id] = edges[n.offset+i];
            const Node& child = nodes[id-1];
            Hand h = turn==Attack ? b.hand_after(turn,m) : n.hand;
            if (h!=child.hand || child.rating<0) continue;
            int value = child.rating;
            if (turn==Defend && m.is_drop()) {
                int away = distance(m.to(),b.king[Defend])-1;
                value = std::max(0,3*value/4-4*away);
            }
            if (value+4>n.rating) {
                n.rating = std::int16_t(value+4);
                n.pick = std::uint16_t(i);
            }
        }
    }

    int expand(Board& b, Side turn, int ply, int left, Value v) {
        engine.budget.visit(ply,&b);
        Key key = position_key(b.key,turn);
        Hand h = b.hand[Attack];
        if (!replay && engine.history.banned(key,h)) throw Stop{"inconsistent proof"};
        // With a separate prefix check, equivalent continuations can
        // share a node. Otherwise distinguish hands in the hash as well
        // as in the comparison to avoid long chains on a single board.
        const bool exact = !prefix && !replay && engine.history.restricted();
        int& slot = top[(exact ? Bounds::index(key,h)>>48 : key) & 65535];
        for (int i=slot; i; i=nodes[i-1].prev) {
            const auto& n = nodes[i-1];
            if (n.key==key && n.height<=left && (n.hand==h || (!exact && covers(h,n.hand))))
                return i;
        }
        // A previous search only suggests a check and a decreasing
        // height. Regenerate all replies on today's board. A missing
        // or illegal edge rejects the suggestion without touching the TT.
        if (replay) {
            v = replay->hint(b,turn,left);
            if (!v.mate()) throw Stop{"inconsistent proof"};
        }
        if (!v.mate()) v = engine.raw_value(b,turn);
        if (!v.mate() || v.len>left)
            v = engine.archive.find(key,h,left,exact && !engine.transfer_prefix_wins());
        if (turn==Attack && !v.mate() && !exact && left>0) {
            // Under pressure the archive discards mates in one. Recover
            // those without changing the table or launching an expensive
            // length search, which could evict other parts of the proof.
            auto& list = engine.frame(ply).moves();
            b.generate(Attack,list);
            if (Move m = b.mate_one(list)) {
                b.play(Attack,m);
                v = Value::win(required_before(need_for_blocks(b),m),1,m.code);
                b.undo(Attack,m);
            }
        }
        if (turn==Attack && !v.mate()) {
            v = engine.restore_check(b,left,ply);
        }
        if (v.mate()) left = v.len;

        // Work with the minimum attacking hand for which a proof was
        // found. The remaining pieces go to the defender, who can only
        // have more replies. For a restricted search this requires a
        // second pass over every possible return with the actual hands.
        Hand extra = v.mate() && !exact ? h-v.hand : 0;
        b.hand[Attack] -= extra;
        b.hand[Defend] += extra;
        auto& f = engine.frame(ply);
        auto& moves = f.moves();
        engine.generate(b,turn,moves);
        if (left < 0 || (!left && moves.size)) throw Stop{"inconsistent proof"};
        if (turn==Attack) {
            Move check = moves.find(v.best);
            if (!check) throw Stop{"inconsistent proof"};
            moves.size = 1;
            moves.moves[0] = check;
        }
        // Save indices in the current frame. Children are fully built
        // before any parent records are appended to the shared vector.
        auto* children = f.children(moves.size);
        int count = 0;
        for (Move m : moves) {
            b.play(turn,m);
            int id = expand(b,other(turn),ply+1,left-1,Value::estimate(1,1,0));
            b.undo(turn,m);
            children[count++].order = id;
        }

        if (nodes.size() >= limit.nodes || edges.size()+count > limit.edges)
            throw Stop{"proof size"};
        // Put an edge with maximal height first. If the same resistance
        // is available with the actual hand, the other edges cannot beat it.
        int start = int(edges.size()), height = 0;
        for (int i=0; i<count; ++i) {
            int id = children[i].order;
            edges.push_back({moves.moves[i],id});
            int upper = nodes[id-1].height + 1;
            if (upper > height) {
                height = upper;
                std::swap(edges[start],edges.back());
            }
        }
        if (height>left) throw Stop{"inconsistent proof"};
        if (keep_checks && turn==Attack) {
            keep_checks->store(position_key(b.key,turn),
                               Value::win(b.hand[Attack],height,edges[start].move.code));
        }
        nodes.push_back({key,b.hand[Attack],{slot},start,std::uint16_t(count),std::uint16_t(height),{0}});
        if (prefix) {
            bool overlap = prefix->covering(key,0,prefix->end)>=0;
            for (int i=start; !overlap && i<start+count; ++i)
                overlap = nodes[edges[i].child-1].touches_prefix;
            nodes.back().touches_prefix = overlap;
        }
        if (rate_paths) rate(nodes.back(),b,turn);
        slot = int(nodes.size());
        b.hand[Attack] += extra;
        b.hand[Defend] -= extra;
        return slot;
    }

    void remember(Previous& previous) const try {
        // At most one eighth of the requested hash, capped at 16 MiB,
        // plus the bucket heads. Release the previous set before copying.
        previous.reset();
        auto bytes = std::min<std::size_t>(16u<<20,engine.table.maximum*sizeof(Bucket)/8);
        if (nodes.size()>bytes/sizeof(Archive::Record)) return;
        auto hints = std::make_shared<Checks>();
        hints->records.reserve(nodes.size());
        if (nodes.size()>Archive::capacity) hints->top.resize(Archive::large);
        for (auto& n : nodes) {
            auto move = n.height&1 ? edges[n.offset].move.code : 0;
            hints->append(n.key,Value::win(n.hand,n.height,move));
        }
        previous = std::move(hints);
    } catch (const std::bad_alloc&) {
        // The current proof is complete even if it cannot be retained.
    }

    // A captured slider may allow a shorter exchange. Instead of
    // dropping another copy at the target, take a block with the
    // slider on the board, drop that block at the target and try
    // taking the next interposition. The original proof often resumes
    // several checks later. Every reply is tested with the real hands.
    Move exchange(Board b, Move drop, int ply, int high, MoveList* lists,
                  int step = 0, Move previous = {}, Move reply = {}) {
        engine.budget.visit(ply,&b);
        MoveList checks;
        b.generate(Attack,checks);
        // Both promotions can win. Try the unpromoted capture first
        // since it is the one most likely to reproduce a known position.
        for (bool promote : {false,true}) for (Move m : checks) {
            if (m.promotes()!=promote) continue;
            if (!step && (!m.capture || m.before!=drop.before)) continue;
            if (step==1 && (!m.is_drop() || m.before!=raw(previous.capture) ||
                            m.to()!=drop.to())) continue;
            if (step==2 && (m.from()!=previous.to() || !m.capture || m.to()!=reply.to())) continue;
            Board q = b;
            q.play(Attack,m);
            MoveList legal;
            q.generate(Defend,legal);
            bool all = legal.size || ending(q)<=high-2;
            for (Move d : legal) {
                Board child = q;
                child.play(Defend,d);
                auto v = engine.at_limit(position_key(child.key,Attack),child.hand[Attack],
                                         Attack,high-4,1,1);
                if (v.mate()) continue;
                if (v.nomate()) { all = false; break; }
                if (step<2 && exchange(child,drop,ply+2,high-4,lists,step+1,m,d)) continue;
                if (step==2 && fit(child,ply+2,high-4,lists)) continue;
                bool won = false;
                engine.try_nodes(2300,[&] { won = engine.can(child,Attack,high-4,0); });
                if (!won) { all = false; break; }
            }
            if (all) {
                engine.store_limit(position_key(b.key,Attack),b.hand[Attack],high,
                                   Value::win(0,high+1,m.code),65535);
                return m;
            }
        }
        return {};
    }

    // Try to fit a complete physical strategy into a shorter window.
    // The index is valid only before measure_demand(). Start from the
    // actual hand at every vertex. Accept a short enough subtree whole,
    // but reopen a long one and regenerate *all* available defences.
    bool fit(Board& b, int ply, int high, MoveList* lists) {
        engine.budget.visit(ply,&b);
        if (high<1) return false;
        Key k = position_key(b.key,Attack);
        Hand h = b.hand[Attack];
        assert(prefix==engine.history.prior.get());
        if (prefix && engine.history.banned(k,h)) return false;
        auto known = engine.at_limit(k,h,Attack,high,1,1);
        if (known.mate()) {
            if (compare && ply<=10) compare->store_limit(k,h,high,known,65535);
            return true;
        }
        const Node* best = nullptr;
        for (int i=top[k&65535]; i; i=nodes[i-1].prev) {
            const Node& n = nodes[i-1];
            if (n.key==k && covers(h,n.hand) && (!best || n.height<best->height))
                best = &n;
        }
        if (!best) return false;
        auto save = [&](int bound, std::uint16_t hint) {
            auto v = Value::win(0,bound+1,hint);
            engine.store_limit(k,h,high,v,65535);
            if (compare && ply<=10) compare->store_limit(k,h,high,v,65535);
            return true;
        };
        Move check = edges[best->offset].move;
        int bound = score(best->height,h!=best->hand);
        if (bound<=high && (!prefix || !best->touches_prefix)) return save(bound,check.code);

        // A long diagonal exchange may be shortened just as the
        // bishop leaves a square near the king. Look for a quick win
        // before descending into the rest of the old proof.
        if (compare && (high&1) && ply<38 && high>=score(60) &&
            check.before==Bishop && !check.is_drop() && distance(b.king[Defend],check.from())<=2) {
            auto quick = engine.scout(b,Attack,0,145'000,Inf);
            if (quick.mate() && score(quick.len,h!=quick.hand)<=high)
                return save(score(quick.len,h!=quick.hand),quick.best);
        }

        // On a long line a small probe every third check can cut off
        // an entire circuit. With many drops on an open board, look
        // for a quicker mate at every check, accounting for flights.
        // A failed probe never supplies a lower bound.
        if (sparse || ply%6==0) {
            auto v = engine.raw_value(b,Attack);
            if (!v.solved())
                v = sparse ? engine.scout(b,Attack,0,45'000,Inf)
                           : engine.scout(b,Attack,0,500,Inf);
            if (v.mate() && score(v.len,h!=v.hand)<=high)
                return save(score(v.len,h!=v.hand),v.best);
        }
        b.play(Attack,check);
        if (prefix && engine.history.banned(position_key(b.key,Defend),b.hand[Attack])) {
            b.undo(Attack,check);
            return false;
        }
        auto& replies = lists[ply/2];
        b.generate(Defend,replies);
        bool fits = replies.size || ending(b)<=high-2;
        for (Move d : replies) {
            b.play(Defend,d);
            fits = fit(b,ply+2,high-4,lists);
            b.undo(Defend,d);
            if (!fits) break;
        }
        if (!fits) {
            // The old reply subtree may admit a quicker finish, or
            // contain a block which is futile under the current rules.
            Board copy = b;
            engine.try_nodes(sparse ? 4'000'000 : 3300,[&] {
                fits = engine.can(copy,Defend,high-2,0);
            });
        }
        if (compare && fits) {
            Key after = position_key(b.key,Defend);
            auto v = Value::win(0,high-1);
            engine.store_limit(after,b.hand[Attack],high-2,v,65535);
            if (ply<=10) compare->store_limit(after,b.hand[Attack],high-2,v,65535);
        }
        b.undo(Attack,check);
        if (!fits && compare && (high&1) && high>=13 && ply<=8 && check.is_drop() &&
            (check.before==Rook || check.before==Bishop) && b.pieces[Attack][check.before])
            if (Move m = exchange(b,check,ply,high,lists)) return save(high,m.code);
        return fits && save(high,check.code);
    }

    // Every child has a smaller index. At an attacking node the
    // defender's hand does not change. At a defensive node translate
    // each child's upper demand back across its drop or capture.
    // The parity of a mate tells us whose turn it is, even at a leaf.
    void measure_demand() {
        for (auto& n : nodes) {
            Hand upper = 0;
            for (int i=n.offset; i<n.offset+n.width; ++i) {
                auto [m,c] = edges[i];
                Hand h = nodes[c-1].demand;
                if (!(n.height&1)) h = demand_before(h,m);
                upper = hand_max(upper,h);
            }
            n.demand = upper;
        }
    }

    // For a fixed winning strategy, the maximum attainable length can
    // only decrease as the defender loses material. A cached length is
    // exact throughout the interval [need, available]. Outside that
    // interval the upper bound may still be useful for cutting off siblings.
    Way longest(int id, Side turn, Hand available, int ply) {
        auto& n = nodes[id-1];
        available = hand_min(available,n.demand);
        int upper = n.height;
        for (int i=n.seen; i; i=ways[i-1].prev) {
            const auto& v = ways[i-1];
            // Its witness still fits and already attains the upper
            // bound. Other types in the two hands may be incomparable.
            if (v.len==upper && covers(available,v.need)) return v;
            if (covers(v.available,available)) {
                if (covers(available,v.need)) return v;
                upper = std::min(upper,int(v.len));
            }
        }
        engine.budget.visit(ply);
        Way best{0,available,0,n.seen,0,0};
        for (int i=n.offset; i<n.offset+n.width; ++i) {
            auto [m,c] = edges[i];
            if (nodes[c-1].height < best.len) continue;
            Hand h = available;
            if (turn==Defend) {
                if (m.is_drop()) {
                    if (!(h & field(m.before))) continue;
                    h -= unit(m.before);
                } else if (m.capture) h += unit(raw(m.capture));
            }
            Way w = longest(c,other(turn),h,ply+1);
            if (w.len+1>best.len) {
                best.need = turn==Defend ? required_before(w.need,m) : w.need;
                best.child = c;
                best.move = m.code;
                best.len = w.len+1;
                if (best.len>=upper) break;
            }
        }
        // Many orders of interposition can reach a single node with
        // different reserves. In a large graph, keep the length table
        // for forks. A forced stretch can be replayed from the next
        // fork with the actual hand, even if its only drop is illegal.
        if (n.width<=1 && (nodes.size()>limit.ways/8 || ways.size()>=limit.ways/2))
            return best;
        if (ways.size() >= limit.ways) throw Stop{"proof size"};
        ways.push_back(best);
        n.seen = int(ways.size());
        return best;
    }

    enum class Guide { Example, Limited, Exact };
    // A line strewn with blocking drops often visits many positions
    // that will disappear during minimisation. Among similarly long
    // defences, try a board move first, then a nearer block if there
    // is no suitable board move. This chooses a path through the proof. Never
    // replace the upper bound on *all* replies with that path's length.
    void guide(const Board& b, int id, int ply, Way& way, Guide mode) {
        bool minimising = mode==Guide::Exact;
        int from = (way.move >> 7) & 127;
        int to = way.move & 127;
        if (from<None) {
            // Two moving blocks on the same square can leave radically
            // different continuations. Prefer the adjacent man if the
            // proof lengths differ by at most one pair of moves. A long
            // move may have removed a guard from elsewhere on the board.
            // Only the guide changes. Retain way.len for all defences.
            if (!minimising || way.len<32 || b.at(to) || distance(from,to)<=1) return;
            const Node& n = nodes[id-1];
            int best = way.len-3;
            for (int i=n.offset; i<n.offset+n.width; ++i) {
                auto [m,c] = edges[i];
                if (m.to()!=to || !m.interposes() || distance(m.from(),to)!=1 ||
                    nodes[c-1].height+1<=best) continue;
                int len = longest(c,Attack,b.hand[Defend],ply+1).len+1;
                if (len>best) {
                    best = len;
                    way.move = m.code;
                    way.child = c;
                }
            }
            return;
        }
        Move take = edges[nodes[way.child-1].offset].move;
        if (take.to()!=to) return;
        const Node& n = nodes[id-1];
        // A proof can give the attacker a whole extra circuit after
        // taking a drop, even when a much faster mate is available.
        // Prefer a substantial board continuation when choosing which
        // suffix to minimise first. Keep the ordinary example stable.
        int target = way.len-(minimising && way.len>=64 ? way.len/4 : 4);
        // A proof already using less material than the attacker holds
        // can include a string of dispensable blocks. In a local search,
        // allow one pair of moves per square back to the king.
        if (mode==Guide::Limited && nodes[way.child-1].hand!=b.hand[Attack])
            target = std::min(target,way.len-2*distance(b.king[Defend],to));
        bool ordinary = false;
        int best = -1;
        for (int i=n.offset; i<n.offset+n.width; ++i) {
            auto [m,c] = edges[i];
            if (m.is_drop()) continue;
            ordinary = true;
            if (nodes[c-1].height+1 < target || nodes[c-1].height+1 <= best) continue;
            int len = longest(c,Attack,b.hand_after(Defend,m),ply+1).len+1;
            if (len >= target && len > best) {
                way.move = m.code;
                way.child = c;
                best = len;
            }
        }
        // A distant block can surrender a piece and shorten the mate
        // dramatically once we optimise the attack. If all flights end
        // early, allow a nearer block even when there *are* flights.
        if (ordinary && best>=target) return;
        if (ordinary && mode!=Guide::Limited && (!minimising || way.len<128)) return;
        if (!ordinary) target = way.len-4;
        int near = distance(b.king[Defend],to);
        const int far = near;
        // On a long ray the strategy can play drop, capture on every
        // intervening square. Allow two plies per square skipped when
        // the first capture advances the checker towards the king.
        const bool along_ray = !take.is_drop() &&
            (table::between[b.king[Defend]][take.from()] & bit(to));
        best = way.len;
        for (int i=n.offset; i<n.offset+n.width; ++i) {
            auto [m,c] = edges[i];
            if (!m.is_drop() || !(b.hand[Defend] & field(m.before))) continue;
            int d = distance(b.king[Defend],m.to());
            if (d>near || (d==near && nodes[c-1].height+1<=best)) continue;
            int minimum = along_ray ? std::min(target,way.len-2*(far-d)) : target;
            // With ordinary replies and a local horizon, allow for
            // just the observed drop and immediate capture. A second
            // skipped square might be a genuinely useful defence.
            if (ordinary && mode==Guide::Limited) minimum = way.len-2;
            if (nodes[c-1].height+1 < minimum) continue;
            int len = longest(c,Attack,b.hand_after(Defend,m),ply+1).len+1;
            if (len >= minimum && (d < near || len > best)) {
                way.move = m.code;
                way.child = c;
                best = len;
                near = d;
            }
        }
    }
};

// Check a disproof by building a closed set of attacking positions.
// Every legal check must have a legal reply into the set. A cycle is fine:
// the defender can follow those replies indefinitely. The table suggests
// moves, but no table verdict or hand dominance alone terminates a branch.
struct Solver::Impl::Refutation {
    Impl& engine;
    Diagrams seen;
    // Older stream entries may be expanded again. Keep the active
    // ancestors so a cycle always closes, even after a long sibling.
    struct Ancestor { Diagram diagram; std::uint64_t id; };
    Ancestor active[MaxPly+1]{};
    std::span<const EscapePoint> assumed;
    const EscapePlan* plan = nullptr;
    explicit Refutation(Impl& e) : engine(e) {}

    bool visited(const Board& b, Side turn, int ply) {
        assert(bool(b.checkers(Defend)) == (turn==Defend));
        const bool rolling = plan != nullptr;
        if (rolling && seen.count()>=Diagrams::Limit) {
            int at = engine.path.repeat(position_key(b.key,turn),b.hand[Attack],true);
            if (at>=0 && active[at].id && active[at].diagram==Diagram::pack(b)) {
                return true;
            }
        }
        unsigned earlier = 0;
        auto result = seen.insert(b,&earlier,rolling);
        if (result==Diagrams::Full) throw Stop{"proof size"};
        if (rolling && result==Diagrams::Added) {
            assert(turn==Attack);
            active[ply] = {Diagram::pack(b),seen.count()};
        }
        if (result==Diagrams::Present) return true;
        return false;
    }

    static bool covered(const Board& b, const Board& proved) {
        return covers(proved.hand[Attack],b.hand[Attack]) &&
               covers(b.hand[Defend],proved.hand[Defend]) &&
               !std::memcmp(b.cell,proved.cell,sizeof(b.cell));
    }

    bool checked(const Board& b) const {
        const auto& set = engine.checked_escapes;
        auto it = std::lower_bound(set.begin(),set.end(),b.key,
                                   [](const Board& a, Key k) { return a.key<k; });
        for (; it!=set.end() && it->key==b.key; ++it)
            if (covered(b,*it)) return true;
        return false;
    }

    void expand(Board& b, Side turn, int ply, std::uint16_t reply = 0) {
        engine.budget.visit(ply,&b);
        const auto& history = plan ? *plan->prefix : engine.history;
        if (!assumed.empty()) {
            // Always re-generate the root checks. A different reply
            // chosen by restore_reply can introduce an earlier dependency
            // than the search did. Include it before closing this suffix.
            if (turn==Attack && ply) {
                auto k = position_key(b.key,Attack) ^ history.salt;
                auto& group = *engine.joint;
                int i = history.covering(k,b.hand[Attack],group.last);
                if (i>=0) {
                    if (!covered(b,assumed[i].position)) throw Stop{"inconsistent proof"};
                    group.first = std::min(group.first,i);
                    return;
                }
            }
        } else if (history.end>=0) {
            auto plain = position_key(b.key,turn) ^ engine.history.salt;
            int at = history.find(plain,b.hand[Attack],history.end);
            if (at>=0) {
                return;
            }
        }
        if (turn==Attack) {
            if (!engine.checked_escapes.empty() && checked(b)) return;
            if (visited(b,turn,ply)) return;
        } else {
            if (plan && !reply) {
                const auto key = b.key ^ engine.history.salt;
                const auto& saved = plan->replies;
                auto it = std::lower_bound(saved.begin(),saved.end(),key,
                    [](const EscapePoint& p, Key k) { return p.position.key<k; });
                for (; it!=saved.end() && it->position.key==key; ++it) {
                    if (covered(b,it->position)) { reply = it->reply.code; break; }
                }
            }
            if (!reply) reply = engine.restore_reply(b,ply);
        }
        auto& moves = engine.frame(ply).moves();
        engine.generate(b,turn,moves);
        if (turn==Defend) {
            Move m = moves.find(reply);
            if (!m) throw Stop{"inconsistent proof"};
            moves.size = 1;
            moves.moves[0] = m;
        }
        engine.path.push(ply,position_key(b.key,turn),b.hand[Attack],engine.table);
        for (Move m : moves) {
            engine.search_path[ply] = m;
            b.play(turn,m);
            expand(b,other(turn),ply+1);
            b.undo(turn,m);
        }
        engine.path.pop(ply);
    }
};

// The provisional set is private to this engine. It can guide the
// choice of a reply, never terminate the audit. Only a real prefix
// match or an exact diagram already covered by this replay can do so.
void Solver::Impl::replay_escape(Board b, Side turn, Value loss, const EscapePlan& plan) {
    assert(!joint && plan.prefix);
    if (!history.prefix_probe()) {
        // Independent flights carry no assumptions. The short list
        // selects the replies to the first set of checks. Reconstruct
        // their continuations under the same unrestricted ordering.
        assert(turn==Defend && !history.restricted());
        refute(b,turn,loss,&plan);
        return;
    }
    LineProof group{MaxPly-1,MaxPly-1,MaxPly-1,0};
    joint = &group;
    struct Clear {
        Impl& e;
        ~Clear() { e.joint = nullptr; }
    } clear{*this};
    b.key ^= history.salt;
    refute(b,turn,loss,&plan);
}

// Check each member while its replies are still hot. Release the visited
// set between members. The resulting dependencies must close before any
// of these positions can be used by the final, unrestricted recheck.
void Solver::Impl::audit_escape(Board& b, std::span<const EscapePoint> points) {
    assert(history.prefix_probe() && joint && !points.empty());
    auto proof = std::make_unique<Refutation>(*this);
    proof->assumed = points;
    proof->expand(b,Attack,0);
}

void Solver::Impl::refute(Board& b, Side turn, Value root, const EscapePlan* plan) try {
    // The root is lost. No winning check can be recovered from here.
    // Release the larger archive before building the closed escape set.
    if (archive.records.capacity()>=Archive::capacity) archive = {};
    else archive.reset();
    auto proof = std::make_unique<Refutation>(*this);
    proof->plan = plan;
    proof->expand(b,turn,0,root.best);
} catch (const std::bad_alloc&) {
    throw Stop{"proof memory"};
}

// Look for two checks from a little later in the guide which, possibly
// in the other order, reach the same position more quickly. This can
// remove a long series of short detours before proving lower bounds.
// The old physical upper bounds are valid only at the old positions.
// Every new defensive node needs an upper bound on all its replies.
void Solver::Impl::shorten_guide(Board b, Side first, Result& guide, std::vector<int>& upper) {
    auto& moves = guide.pv;
    const bool root = budget.observer && !b.search_ply && !replaying;
    int size = int(moves.size());
    assert(size==int(upper.size()));
    auto side = [first](int i) { return i&1 ? other(first) : first; };
    std::vector<Board> positions;
    positions.reserve(size);
    for (int i=0; i<size; ++i) {
        positions.push_back(b);
        b.play(side(i),moves[i]);
    }
    auto same = [](const Board& a, const Board& b) {
        return a.key==b.key && a.hand[Attack]==b.hand[Attack] && a.hand[Defend]==b.hand[Defend] &&
               !std::memcmp(a.cell,b.cell,sizeof(a.cell));
    };
    auto cap = budget.stats.nodes + 4'194'304;
    if (budget.limits.nodes)
        cap = std::min(cap,budget.stats.nodes+(budget.limits.nodes-budget.stats.nodes)/8);
    // A short physical proof on all other branches is sufficient.
    // An open or interrupted branch simply prevents the substitution.
    auto validate = [&](Board pos, Move check, Move reply, const MoveList& replies, int suffix) {
        int worst = suffix;
        pos.play(Attack,check);
        for (Move x : replies) {
            if (x==reply) continue;
            pos.play(Defend,x);
            auto win = raw_value(pos,Attack);
            if (!win.solved() && budget.stats.nodes<cap) {
                int effort = int(std::min<std::uint64_t>(cap-budget.stats.nodes,1'048'576));
                win = scout(pos,Attack,0,effort,Inf);
            }
            pos.undo(Defend,x);
            if (!win.mate()) return Infinity;
            worst = std::max(worst,score(win.len));
        }
        return worst+2;
    };

    int out = 0;
    auto append = [&](Move m, int high) {
        moves[out] = m;
        upper[out++] = high;
    };
    MoveList checks, replies, next_checks, next_replies;
    auto skip = [&](int i) {
        const Board& start = positions[i];
        int end = std::min(size-1,i+12);
        end -= (end-i)&1;
        budget.visit(0,&start);
        generate(start,Attack,checks);
        for (int a=i+2; a<end; a+=2) {
            Move x = checks.find(moves[a].code);
            if (!x || x==moves[i]) continue;
            Board pos = start;
            pos.play(Attack,x);
            generate(pos,Defend,replies);
            Move d = replies.find(moves[a+1].code);
            if (!d) continue;
            pos.play(Defend,d);
            generate(pos,Attack,next_checks);
            for (int c=i; c<end; c+=2) {
                if (c==a) continue;
                Move y = next_checks.find(moves[c].code);
                if (!y) continue;
                Board final = pos;
                final.play(Attack,y);
                generate(final,Defend,next_replies);
                Move e = next_replies.find(moves[c+1].code);
                if (!e) continue;
                final.play(Defend,e);
                for (int j=end; j>=i+6 && j>std::max(a,c); j-=2) {
                    if (!same(final,positions[j])) continue;
                    int second = validate(pos,y,e,next_replies,upper[j]);
                    if (second+6>=Infinity) continue;
                    int first_reply = validate(start,x,d,replies,second+2);
                    if (first_reply+2>=Infinity || first_reply+2>upper[i]) continue;
                    append(x,first_reply+2);
                    append(d,first_reply);
                    append(y,second+2);
                    append(e,second);
                    return j;
                }
            }
        }
        return 0;
    };
    for (int i=0; i<size;) {
        if (root) budget.mark("guide",i+1,moves[i]);
        int next = side(i)==Attack && i+6<size ? skip(i) : 0;
        if (next) i = next;
        else {
            append(moves[i],upper[i]);
            ++i;
        }
    }
    moves.resize(out);
    upper.resize(out);
    guide.length = out;

    // A distant block in the physical proof may survive for an entire
    // lap. Blocking nearer the king instead can lead to exactly the same
    // position after two different captures, without leaving a temporary
    // obstacle in the guide. Use only a legal replay with a common end.
    // All intermediate positions need new physical upper bounds.
    if (out<96 || budget.stats.nodes>=cap) return;
    if (out!=size) {
        b = positions.front();
        for (int i=0; i<out; ++i) {
            positions[i] = b;
            b.play(side(i),moves[i]);
        }
    }
    std::vector<Move> replay;
    std::vector<Board> states;
    std::vector<int> highs;
    auto replace = [&](int i, Move drop) {
        Board pos = positions[i];
        replay.clear();
        states.clear();
        int j = i;
        for (; j<std::min(i+202,out-1); ) {
            Side turn = side(j);
            generate(pos,turn,checks);
            Move m = checks.find(j==i ? drop.code : moves[j].code);
            if (!m) return i;
            states.push_back(pos);
            replay.push_back(m);
            pos.play(turn,m);
            if (same(pos,positions[++j])) break;
        }
        if (!same(pos,positions[j])) return i;
        int high = upper[j];
        highs.resize(j-i);
        for (int k=j-1; k>i; --k) {
            if (side(k)==Defend) {
                generate(states[k-i],Defend,next_replies);
                high = validate(states[k-i-1],replay[k-i-1],replay[k-i],next_replies,high);
            } else high += 2;
            if (high>=Infinity) return i;
            highs[k-i] = high;
        }
        std::copy(replay.begin(),replay.end(),moves.begin()+i);
        std::copy(highs.begin()+1,highs.end(),upper.begin()+i+1);
        return j-1;
    };
    for (int i=0; i+2<out && budget.stats.nodes<cap; ++i) {
        Move m = moves[i];
        if (side(i)!=Defend || !m.is_drop() || moves[i+1].to()==m.to()) continue;
        int king = positions[i].king[Defend];
        int span = distance(m.to(),king);
        if (span<2) continue;
        if (root) budget.mark("guide",i+1,m);
        generate(positions[i],Defend,replies);
        for (Move x : replies) {
            if (!x.is_drop() || x.before!=m.before || distance(x.to(),king)>=span) continue;
            auto active = budget.trial(positions[i],x);
            int next = replace(i,x);
            if (next>i) { i = next; break; }
        }
    }
}

// A legal hint can yield a winning strategy far longer than the
// intended line. Repair it in isolation. For a whole family of
// interpositions share one graph, then test the actual hands after
// each legal reply. For a subsequent tie comparison also retain proved
// upper bounds near the root. A failed repair proves no lower bound.
bool Solver::Impl::repair_strategy(Board b, std::span<const Move> hint, int target, int block,
                                   PN sibling_cap, std::vector<Move>* earlier_replies) {
    const bool compare_replies = earlier_replies!=nullptr;
    assert(rules!=Rules::Legal && !joint && history.end<0 &&
           !history.watch && retraced.empty() && !checking_retraces);
    assert(!compare_replies || (block==1 && !history.prior && history.verified));
    const Side turn = block<0 ? Attack : Defend;
    auto trial = std::make_unique<Impl>(64);
    trial->start(b,budget.limits,turn==Defend,rules);
    TrialBudget charge(budget,trial->budget);
    trial->archive.enabled = true;
    if (turn==Attack) {
        if (!hint.empty() && !trial->seed_line(b,Attack,hint)) return false;
    } else {
        // A reordered guide may diverge from the recorded positions.
        // Reconstruct its own board keys and reserves at each move.
        std::vector<LinePoint> line(hint.size());
        Board start = b;
        start.undo(Attack,hint[block-1]);
        for (int i=block-1; i<int(hint.size()); ++i) {
            Side side = Side(i&1);
            line[i] = {position_key(start.key,side),start.hand[Attack],hint[i]};
            start.play(side,hint[i]);
        }
        if (!bishop_block(line,block)) return false;
        trial->seed_diagonal_pair(b,line,block);
    }
    assert(!sibling_cap || (turn==Attack && hint.empty() && !history.restricted()));
    auto win = sibling_cap ? trial->scout(b,Attack,0,98'000'000,Inf) :
               turn==Defend ? trial->raw_value(b,Defend) :
               hint.empty() ? trial->initial_proof(b,Attack) : trial->search_root(b,Attack);
    if (!win.mate()) return false;
    bool within = !history.prior && score(win.len,b.hand[Attack]!=win.hand)<=target;
    if (within && !compare_replies) return true;
    trial->archive.enabled = false;
    auto proof = std::make_unique<Proof>(*trial);
    proof->prefix = history.prior.get();
    try {
        proof->expand(b,turn,0,win.len,win);
    } catch (Stop stop) {
        if (std::string_view(stop.reason)=="proof size") return within;
        throw;
    }
    // A different block one pair earlier changes the piece on the
    // board and the pieces left in hand. Try the same check against
    // the other drops on that square while the graph is still live.
    // Each position has to earn its own upper bound in fit() below.
    std::vector<Board> previous;
    if (block>=2 && hint[block-2].is_drop()) {
        Move check = hint[block-1], main = hint[block-2];
        Board before = b;
        before.undo(Attack,check);
        before.undo(Defend,main);
        MoveList replies;
        before.generate(Defend,replies);
        trial->archive.enabled = true;
        for (Move d : replies) {
            if (d==main || !d.is_drop() || d.to()!=main.to()) continue;
            Board pos = before;
            pos.play(Defend,d);
            Key key = position_key(pos.key,Attack);
            Hand h = pos.hand[Attack];
            if (history.banned(key,h) || at_limit(key,h,Attack,target+2,1,1).solved())
                continue;
            MoveList checks;
            pos.generate(Attack,checks);
            Move m = checks.find(check.code);
            if (!m) continue;
            Board after = pos;
            after.play(Attack,m);
            auto v = trial->scout(after,Defend,0,60'000,Inf);
            if (!v.mate() && !trial->raw_value(pos,Attack).mate()) continue;
            auto attack = trial->scout(pos,Attack,0,20'000,Inf);
            if (!attack.mate()) continue;
            Board copy = pos;
            try {
                proof->expand(copy,Attack,0,attack.len,attack);
                previous.push_back(pos);
            } catch (Stop stop) {
                if (std::string_view(stop.reason)!="proof size") throw;
                break;
            }
        }
        trial->archive.enabled = false;
    }
    auto elapsed = trial->budget;
    trial->start(b,elapsed.limits,true,rules);
    trial->budget = elapsed;
    trial->long_line = true;
    // Discard the unrestricted table before any upper bound can
    // cross back to the caller. All shortcuts, fresh scouts and
    // comparisons below now respect the caller's actual prefix.
    trial->history.prior = history.prior;
    // Scouts can use every ordinary frame. Keep the live reply lists
    // separate and off the call stack on long lines.
    auto lists = std::make_unique_for_overwrite<MoveList[]>(length(target)/2+2);
    if (sibling_cap) {
        proof->sparse = true;
        trial->direct_window = true;
    }
    if (compare_replies) proof->compare = this;
    if (turn==Attack) return proof->fit(b,0,target,lists.get());
    MoveList legal;
    b.generate(Defend,legal);
    bool all = true;
    for (Move d : legal) {
        Board child = b;
        child.play(Defend,d);
        Key k = position_key(child.key,Attack);
        Hand h = child.hand[Attack];
        if (history.banned(k,h)) return false;
        if (at_limit(k,h,Attack,target-2,1,1).mate()) continue;
        // Capturing a rook can permit the same exchange a circuit
        // earlier. Save its continuation before trying to shorten it.
        if (compare_replies && d.before==Rook)
            proof->fit(child,0,target-2,lists.get());
        bool earlier = compare_replies && proof->fit(child,0,target-3,lists.get());
        if (earlier) earlier_replies->push_back(d);
        if (earlier || proof->fit(child,0,target-2,lists.get()))
            store_limit(k,h,target-2,Value::win(0,target-1-int(earlier)),65535);
        else all = false;
    }
    for (Board& pos : previous)
        if (proof->fit(pos,0,target+2,lists.get()))
            store_limit(position_key(pos.key,Attack),pos.hand[Attack],target+2,
                        Value::win(0,target+3),65535);
    return within || all;
}

// Reconstruct before an independent search replaces the table. Only
// retain the attacker's choices. Final recovery will regenerate all
// replies and recheck the strategy with the actual hand.
void Solver::Impl::retain_strategy(Board b, Value v, Archive& retained) {
    auto proof = std::make_unique<Proof>(*this);
    proof->keep_checks = &retained;
    proof->expand(b,Attack,0,v.len,v);
}

// A strategy built with or without a prefix can represent many allocations
// of captured pieces at once. Expand every defence with the weakest
// attacking hand first. Only subtrees containing a board from the
// prefix need a second pass with the actual hands.
void Solver::Impl::confirm_prefix(Board b, Side first, Value v, const History* prior, CheckedProof& out,
                                  const Checks* replay) try {
    assert(history.end<0 && v.mate());
    auto graph = std::make_shared<Proof>(*this);
    graph->prefix = prior;
    graph->replay = replay;
    // A previous USI search can supply the checks even when the user
    // changes OPTIMAL_LIMIT. Rate the replies while expanding them,
    // since recover() will reuse this graph without a second traversal.
    graph->rate_paths = replay && !prior && Proof::rate_length(v.len);
    int root = graph->expand(b,first,0,v.len,v);
    graph->replay = nullptr;
    auto returns = [&](auto&& self, int id, Side turn, int ply) -> bool {
        const auto& n = graph->nodes[id-1];
        if (!n.touches_prefix) return false;
        budget.visit(ply,&b);
        assert(n.key==position_key(b.key,turn) && covers(b.hand[Attack],n.hand));
        if (prior->find(n.key,b.hand[Attack],prior->end)>=0) return true;
        for (int i=n.offset; i<n.offset+n.width; ++i) {
            auto [m,child] = graph->edges[i];
            // Extra attacking material can remove a defensive drop.
            if (turn==Defend && m.is_drop() && !number(b.hand[Defend],m.before)) continue;
            b.play(turn,m);
            bool hit = self(self,child,other(turn),ply+1);
            b.undo(turn,m);
            if (hit) return true;
        }
        return false;
    };
    if (prior && returns(returns,root,first,0)) return;
    graph->prefix = nullptr;
    if (prior) for (auto& n : graph->nodes) n.seen = 0; // replaces touches_prefix for longest()
    out = {std::move(graph),root};
} catch (Stop stop) {
    // If a trial strategy cannot be recovered, retry under the real
    // restrictions. A stop request or the caller's limit must propagate.
    if (std::string_view(stop.reason)=="proof size" ||
        std::string_view(stop.reason)=="inconsistent proof") return;
    throw;
}

// The graph is a winning strategy, possibly shared by positions
// with different hands. Use the real reserves at each edge. The
// longest physical line bounds every continuation through this node.
int Solver::Impl::Cursor::upper_bound(int node, Side turn, Hand attack, Hand defence, int ply) const {
    auto way = proof->longest(node,turn,defence,ply);
    return score(way.len,attack!=proof->nodes[node-1].hand);
}

std::vector<Solver::Impl::Cursor::Branch>
Solver::Impl::Cursor::branches(const Board& b, Side turn, int node, int ply) const {
    const auto& n = proof->nodes[node-1];
    std::vector<Branch> moves;
    moves.reserve(n.width);
    for (int i=n.offset; i<n.offset+n.width; ++i) {
        auto [m,child] = proof->edges[i];
        if (m.is_drop() && !number(b.hand[turn],m.before)) continue;
        Hand attack = turn==Attack ? b.hand_after(turn,m) : b.hand[Attack];
        Hand defence = turn==Defend ? b.hand_after(turn,m) : b.hand[Defend];
        moves.push_back({m,child,upper_bound(child,other(turn),attack,defence,ply+1)});
    }
    return moves;
}

void Solver::Impl::recover(Board b, Side turn, Value v, Result& result, ProofLine line,
                           std::vector<int>* upper_bounds, Cursor* cursor, CheckedProof* checked,
                           Previous* previous) try {
    archive.enabled = false;
    const bool prepared = checked && checked->graph;
    auto proof = prepared ? std::move(checked->graph) : std::make_shared<Proof>(*this);
    // A checked root also has an attacking suffix. Its checks can be
    // needed repeatedly while minimising different blocking replies.
    if (upper_bounds && v.len>=96 && !long_line &&
        !history.restricted() && rules!=Rules::Legal)
        proof->keep_checks = &archive;
    const bool use_ratings = upper_bounds && !cursor && !long_line && (v.len<64 || line==ProofLine::Guide) &&
                             rules!=Rules::Legal && Proof::rate_length(v.len) &&
                             !history.restricted() && !history.watch;
    if (!prepared) proof->rate_paths = use_ratings;
    int id = prepared ? checked->root : proof->expand(b,turn,0,v.len,v);
    proof->measure_demand();
    if (cursor) *cursor = {proof,id};
    const auto& root = proof->nodes[id-1];
    // Each ply earns four points before the discounts for drops.
    // In a long chase, repeated useful blocks can shrink this estimate
    // too far. If less than a third survives, compare actual lengths
    // locally instead. Neither choice affects the proof's upper bounds.
    bool rated = use_ratings && root.rating>=0 && root.hand==b.hand[Attack] &&
                 (v.len<128 || 3*root.rating>=4*v.len);
    bool compare = rated && v.len<64;
    int left = v.len;
    std::vector<std::pair<Key,Hand>> route;
    for (;;) {
        auto way = proof->longest(id,turn,b.hand[Defend],int(route.size()));
        if (way.len>left) throw Stop{"inconsistent proof"};
        if (!way.child) {
            if (turn!=Defend) throw Stop{"inconsistent proof"};
            generate(b,turn,generated);
            if (generated.size) throw Stop{"inconsistent proof"};
            break;
        }
        if (turn==Defend && rated) {
            const auto& node = proof->nodes[id-1];
            auto [m,child] = proof->edges[node.offset+node.pick];
            // A string of drops can make the physical longest line
            // expensive to minimise. On a short proof accept the clean
            // line only if it first replaces a drop by a substantial
            // board continuation. A different drop may give away a
            // crucial piece. way.len still bounds ALL replies.
            if (compare && m.code!=way.move) {
                Move old;
                old.code = way.move;
                rated = old.is_drop() && !m.is_drop() &&
                        3*(proof->nodes[child-1].height+1)>=2*way.len;
                compare = false;
            }
            if (rated) {
                way.child = child;
                way.move = m.code;
            }
        } else if (turn==Defend && line==ProofLine::Guide)
            proof->guide(b,id,int(route.size()),way,
                         !upper_bounds ? Proof::Guide::Example :
                         cursor ? Proof::Guide::Limited : Proof::Guide::Exact);
        // Different proofs can provide a shortcut back to a position
        // already on the line. Play the later winning strategy immediately.
        auto state = std::pair{position_key(b.key,turn),b.hand[Attack]};
        auto pos = std::find(route.begin(),route.end(),state);
        if (pos!=route.end()) {
            route.erase(pos,route.end());
            result.pv.resize(route.size());
            if (upper_bounds) upper_bounds->resize(route.size());
        }
        route.push_back(state);
        auto& moves = frame(0).moves();
        generate(b,turn,moves);
        Move m = moves.find(way.move);
        if (!m) throw Stop{"inconsistent proof"};
        if (upper_bounds) {
            bool spare = b.hand[Attack]!=proof->nodes[id-1].hand;
            upper_bounds->push_back(score(way.len,spare));
        }
        b.play(turn,m);
        result.pv.push_back(m);
        turn = other(turn);
        left = way.len-1;
        id = way.child;
    }
    result.length = int(result.pv.size());
    result.surplus = b.hand[Attack] != 0;
    if (previous) proof->remember(*previous);
} catch (const std::bad_alloc&) {
    throw Stop{"proof memory"};
}

}  // namespace tsume
