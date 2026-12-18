#include "engine.hpp"
#include <cmath>

namespace tsume {
using namespace search;
namespace {

// A dropped sacrifice can rewind a lance chase. The king takes the
// sacrifice, a lance takes its counterpart and the sacrifice is dropped
// in between. Taking that block, a king recapture and two lance drops
// reproduce the starting position. This is only a trigger for a trial.
bool lance_exchange(const Board& root, Move main) {
    if (main.before!=Lance || main.capture!=Lance || main.promotes()) return false;
    const int k = root.king[Defend];
    if (main.to()!=k+9 || main.from()!=k+18 || rank(k)==0) return false;
    MoveList checks;
    root.generate(Attack,checks);
    for (Move x : checks) {
        if (!x.is_drop() || x.to()!=k-9) continue;
        Board b = root;
        auto play = [&](Side turn, Move m) {
            MoveList legal;
            b.generate(turn,legal);
            auto move = legal.find(m.code);
            if (!move) return false;
            b.play(turn,move);
            return true;
        };
        b.play(Attack,x);
        if (play(Defend,Move(k,x.to(),King,x.before)) && play(Attack,main) &&
            play(Defend,Move::drop(x.before,k)) &&
            play(Attack,Move(main.to(),k,Lance,x.before)) &&
            play(Defend,Move(x.to(),k,King,Lance)) &&
            play(Attack,Move::drop(Lance,main.from())) &&
            play(Defend,Move::drop(Lance,main.to())) && same_position(b,root))
            return true;
    }
    return false;
}

}  // namespace

// The roots of these small searches are often interrupted before
// they can save an estimate. Retain the last completed iteration
// for move ordering only.
Value Solver::Impl::escape_probe(Board b, Side turn, int nodes) {
    b.key ^= history.salt;
    auto v = raw_value(b,turn);
    const auto stop = budget.stats.nodes+nodes;
    for (PN threshold=32; !v.solved() && budget.stats.nodes<stop; threshold*=2) {
        auto t = scout(b,turn,0,Strategy::Escape,int(stop-budget.stats.nodes),
                         threshold,0,3,512);
        if (t.pn==1 && t.dn==1) break;
        v = t;
        if (threshold>=Inf/2) break;
    }
    if (!v.solved() && nodes) {
        auto saved = raw_value(b,turn);
        if (saved.solved() || (saved.best && v.pn==1 && v.dn==1)) return saved;
    }
    return v;
}

// Grow a set of attack positions which the defender can keep revisiting.
// Each node has one obligation for EVERY check: find a physical disproof,
// or lead back into the set. A solution for any member would imply a
// strictly shorter solution for another member (also after transferring
// to a stronger hand). Neither a depth cutoff nor a small scout closes an
// obligation. A failed reply rolls back the whole dependent suffix.
//
// There is one exception: the chosen check at the exact starting hand.
// In a test for a dual the starting position is forbidden. All weaker
// versions must still refute that check. See force_check for the distinct
// argument used when proving a lower bound on the score.
struct Solver::Impl::EscapeSet {
    Impl& e;
    int used = 0;
    std::vector<EscapePoint>* guide = nullptr;
    bool rook_seen = false;
    bool remember(const Board& b, Move d) {
        // Missing choices can be recovered by searching again during
        // replay. Retain the links chosen outside the ordinary table.
        if (guide && guide->size()<32'768) guide->push_back({b,d});
        return true;
    }
    struct Reply { Move move; double priority; };
    struct Pending { Move check; std::vector<Reply> replies; int order; };

    void rollback(int n, std::size_t mark) {
        if (guide) guide->resize(mark);
        while (used>n) {
            auto& node = e.history.nodes[--used];
            auto& head = e.history.top[node.key&8191];
            assert(head==used+1);
            head = node.prev;
        }
        // Conditional results proved under a larger set of assumptions
        // must not survive an unsuccessful candidate.
        e.history.set(-1);
        e.history.avoid_prefix();
    }

    static double priority(const Board& b, Move x, Move d, Value v, const Board& child) {
        const int king = b.king[Defend];
        MoveList checks;
        child.generate(Attack,checks);
        double merit = 0.25*std::log(double(v.pn)/v.dn)-0.08*checks.size;
        if (d.capture) merit += raw(d.capture)>=Bishop ? 23 : 4;
        if (d.is_drop()) {
            if (x.before==Lance && d.before==(x.is_drop() ? Lance : Gold) &&
                distance(d.to(),king)==1) merit += 3;
            if (d.before==Pawn) merit += 0.25;
        }
        if (d.before==King) merit += d.capture ? -0.6 : 0.25;
        if (d.interposes() && d.before==Tokin)
            merit += rank(d.from())==rank(d.to()) ? 6.5 : 0.5;
        return merit;
    }

    bool covered(const Board& b) const {
        return e.history.covering(position_key(b.key,Attack),b.hand[Attack],used-1)>=0;
    }

    // On an open board the checker may give itself up at a different
    // square on the next move. Taking it can restore a position with
    // one less man in hand. Keep both the chase after the sacrifice
    // and the checks that decline it in the SAME set. Every returned
    // hand still needs all the legal checks that it can make.
    Value narrow(Board b, Side turn, int effort) {
        b.key ^= e.history.salt;
        auto v = e.raw_value(b,turn);
        if (v.solved()) return v;
        return e.scout(b,turn,0,Strategy::Escape,effort,Inf,0,1,32);
    }

    bool retain(const Board& q, Value result) {
        if (!result.nomate()) return false;
        MoveList moves;
        q.generate(Defend,moves);
        // A transferred disproof need not carry a move. The replay
        // will have to recover one for the actual hands.
        if (Move d = moves.find(result.best)) remember(q,d);
        return true;
    }

    static int flight(const Board& q, Move x, Move d, const Board& child) {
        MoveList checks;
        child.generate(Attack,checks);
        int merit = -3*checks.size;
        if (d.before!=King) return merit+(raw(d.capture)>=Bishop ? 230 : -90);
        int k = q.king[Defend];
        int delta = rank(d.to())-rank(k);
        int rim = std::min(file(d.to()),8-file(d.to()));
        if (d.capture) {
            if (d.to()==x.to() && !x.promotes()) merit += 100;
            else if (d.capture==Pawn) merit -= 40;
            else if (d.to()==x.to() && rank(k)>=2) merit += 42;
        }
        // Trying to escape a wall of pawns by running down a file
        // can require several successive sacrifices. Near the first
        // rank also try leaving the file before the next drop.
        if (x.is_drop() && x.before==Pawn && rank(k)<=1)
            return merit+(!delta && rim<std::min(file(k),8-file(k)) ? 200 : -10);
        return merit+28*delta+(rim==1 ? 16 : rim);
    }

    Move link(const Board& q) const {
        MoveList replies;
        q.generate(Defend,replies);
        for (Move d : replies) {
            Board r = q;
            r.play(Defend,d);
            if (covered(r)) return d;
        }
        return {};
    }

    Move chase_reply(const Board& q, Move x, int depth) {
        MoveList replies;
        q.generate(Defend,replies);
        std::vector<Reply> candidates;
        for (Move d : replies) {
            Board r = q;
            r.play(Defend,d);
            auto v = narrow(r,Attack,138'000);
            if (v.nomate()) return d;
            // A direct capture may already be an effective escape.
            // Let the simpler flight search handle this case first.
            if (!depth && d.capture && d.to()==x.to() && !v.mate()) return {};
            if (!v.mate()) candidates.push_back({d,double(flight(q,x,d,r))});
        }
        std::stable_sort(candidates.begin(),candidates.end(),[](Reply a, Reply b) {
            return a.priority>b.priority;
        });
        for (auto [d,priority] : candidates) {
            Board r = q;
            r.play(Defend,d);
            auto v = narrow(r,Attack,980'000);
            if (v.nomate() || (!v.mate() && chase(r,depth))) return d;
        }
        return {};
    }

    bool chase(const Board& b, int depth) {
        if (depth>15 || used>=MaxPly-1) return false;
        const int start = used;
        const auto mark = guide ? guide->size() : 0;
        e.history.add(used++,position_key(b.key,Attack),b.hand[Attack]);
        MoveList checks;
        b.generate(Attack,checks);
        std::vector<Move> todo;
        for (Move x : checks) {
            Board q = b;
            q.play(Attack,x);
            if (Move d = link(q)) { remember(q,d); continue; }
            auto v = narrow(q,Defend,50'000);
            if (v.mate()) { rollback(start,mark); return false; }
            if (!retain(q,v)) todo.push_back(x);
        }
        // Split pawn drops and checking moves of the same gold or
        // silver early. First settle the unrelated checks, especially
        // by a distant bishop, on their own.
        auto effort = [&](Move x) {
            int row = rank(b.king[Defend]);
            if (x.before==Pawn && (x.is_drop() || x.promotes())) return 1'240'000;
            if (x.before==Gold || x.before==Silver) {
                if (!x.is_drop()) return 1'200'000;
                if (row>=4) return 7'500'000;
                if (row==3 && rank(x.to())>=4) return 3'700'000;
                return 18'900'000;
            }
            return 41'000'000;
        };
        std::stable_sort(todo.begin(),todo.end(),[&](Move x, Move y) {
            return effort(x)>effort(y);
        });
        for (Move x : todo) {
            Board q = b;
            q.play(Attack,x);
            if (Move d = link(q)) { remember(q,d); continue; }
            auto v = narrow(q,Defend,effort(x));
            if (!v.solved()) {
                if (Move d = chase_reply(q,x,depth+1)) { remember(q,d); continue; }
                v = narrow(q,Defend,60'000'000);
            }
            if (!retain(q,v)) { rollback(start,mark); return false; }
        }
        return true;
    }

    Move start_chase(const Board& root, int checker) {
        assert(!e.joint && !e.history.restricted());
        e.history.avoid_prefix();
        LineProof group{MaxPly-1,MaxPly-1,MaxPly-1,0};
        e.joint = &group;
        struct Clear { Impl& t; ~Clear() { t.joint = nullptr; } } clear{e};
        return chase_reply(root,Move::drop(root.at(checker),checker),0);
    }

    // Among long checking drops, try the nearest block. A more distant
    // lance often gives exactly the same child after taking the block.
    // Failure here simply declines to certify the set.
    static Move close_block(const Board& q, Move x, const MoveList& replies) {
        int king = q.king[Defend];
        if (!x.is_drop() || x.before!=Lance || x.to()<king+18 ||
            file(x.to())!=file(king) ||
            !std::all_of(replies.begin(),replies.end(),[](Move d) {return d.is_drop();}))
            return {};
        auto p = number(q.hand[Defend],Lance) ? Lance : Gold;
        return replies.find(Move::drop(p,king+9).code);
    }

    bool prepare(const Board& b, Move x, std::vector<Pending>& todo) {
        Board q = b;
        q.play(Attack,x);
        MoveList replies;
        q.generate(Defend,replies);
        for (Move d : replies) {
            Board r = q;
            r.play(Defend,d);
            if (covered(r)) return remember(q,d);
        }
        if (Move d = close_block(q,x,replies)) {
            todo.push_back({x,{{d,1.}},120});
            return true;
        }
        auto t = e.escape_probe(q,Defend,22'000);
        if (t.solved()) return t.nomate();
        std::vector<Reply> choices;
        for (Move d : replies) {
            Board r = q;
            r.play(Defend,d);
            auto u = e.escape_probe(r,Attack,20'000);
            if (u.nomate()) return remember(q,d);
            if (!u.mate()) choices.push_back({d,priority(q,x,d,u,r)});
        }
        if (choices.empty()) return false;
        std::stable_sort(choices.begin(),choices.end(),[](auto a, auto b) {
            return a.priority>b.priority;
        });
        int order = int(choices.size())*3;
        todo.push_back({x,std::move(choices),order});
        return true;
    }

    bool refute(const Board& b, const Pending& t, int depth, int column) {
        Board q = b;
        Move x = t.check;
        q.play(Attack,x);
        const int king = b.king[Defend];
        bool along = file(king)==file(x.to()) &&
                     (x.before==Gold || x.before==Lance || x.before==Pawn);
        bool major = x.before==Horse || x.before==Dragon;
        // Split recurring checks early. Prefer a full search when the
        // king runs out of ranks or leaves the file. With several
        // gold-like defenders the same blocks can keep recurring
        // even after a major piece has been taken.
        int effort = 5'850'000;
        if (rank(king)==0 && (x.before!=Lance || !x.promotes())) effort = 61'000'000;
        else if (x.before==Lance && x.promotes() && rank(x.to())>0) effort = 18'000'000;
        if (file(king)!=column) effort = std::max(effort,35'000'000);
        auto v = e.escape_probe(q,Defend,along || major ? 42'000 : effort);
        if (v.solved()) return v.nomate();
        for (auto [d,preference] : t.replies) {
            Board r = q;
            r.play(Defend,d);
            auto u = e.escape_probe(r,Attack,70'000);
            int more = 0;
            if (file(r.king[Defend])!=column) more = 38'700'000;
            else if (!along && !major) more = 4'500'000;
            else if (major && d.capture)
                more = many(b.pieces[Defend][Gold]) ? 1'800'000 : 32'000'000;
            if (!u.solved() && more) u = e.escape_probe(r,Attack,more);
            if (u.nomate() || (!u.mate() && expand(r,{},depth+1,column))) return remember(q,d);
        }
        return false;
    }

    bool expand(const Board& b, Move skip, int depth, int column) {
        auto prior = e.escape_probe(b,Attack,0);
        if (prior.solved()) return prior.nomate();
        if (depth>124 || used>=MaxPly-1) return false;
        if (b.pieces[Attack][Rook]) rook_seen = true;
        const int start = used;
        const auto mark = guide ? guide->size() : 0;
        e.history.add(used++,position_key(b.key,Attack),b.hand[Attack]);
        std::vector<Pending> todo;
        MoveList checks;
        b.generate(Attack,checks);
        for (Move x : checks) {
            if (x!=skip && !prepare(b,x,todo)) {
                rollback(start,mark);
                return false;
            }
        }
        std::stable_sort(todo.begin(),todo.end(),[](const Pending& a, const Pending& b) {
            return a.order<b.order;
        });
        for (const auto& t : todo) {
            if (!refute(b,t,depth,column)) {
                rollback(start,mark);
                return false;
            }
        }
        return true;
    }

    bool closes(const Board& root, Move main, const History::Node* parent) {
        LineProof group{MaxPly-1,MaxPly-1,MaxPly-1,0};
        e.history.reset();
        e.history.avoid_prefix();
        // In a joint lower bound the current attack is also a valid
        // terminal. In a disproof this extra assumption requires a
        // complete replay: a weaker hand is not an exact prefix hit.
        if (parent) {
            assert(!main);
            e.history.add(used++,parent->key,parent->hand);
        }
        e.joint = &group;
        struct Clear {
            Impl& e;
            ~Clear() { e.joint = nullptr; }
        } clear{e};
        if (!expand(root,main,0,file(root.king[Defend]))) return false;
        if (!main) return true;  // Every check at the root was included.
        // Every strictly weaker hand is covered by removing one man.
        // This includes a return after a neutral capture that failed
        // to credit a piece, even if the real capture would restore it.
        for (int p=Pawn; p<=Rook; ++p) {
            if (!number(root.hand[Attack],p)) continue;
            Board q = root;
            q.give_back(p);
            MoveList legal;
            q.generate(Attack,legal);
            if (Move x = legal.find(main.code)) {
                q.play(Attack,x);
                if (!e.escape_probe(q,Defend,64'000'000).nomate()) return false;
            }
        }
        return true;
    }
};

// A rich attacking hand can sustain a long sequence of pawn drops.
// At each flight first settle the other checks independently. Split
// again at a stubborn pawn check. The promoted pawn can also bring
// the king back to a similar diagram after a capture. Every change
// of material starts its own proof, including all the checks available
// with the new hand. The depth cutoff only abandons a candidate.
Move Solver::Impl::pawn_chase_flight(const Board& root, EscapePlan* plan) {
    assert(!joint && !history.restricted() && many_drops(root));
    // In the middle files a check from the side or behind can leave
    // room for several consecutive contact sacrifices. When the king
    // advances by taking the checker, favour the simpler pawn chase.
    const int king = root.king[Defend];
    if (king==None) return {};
    const Bits near = root.checkers(Defend) & table::step[King][king];
    const bool central = file(king)>=2 && file(king)<=6;
    const bool contacts = central && near && rank(first(near))<=rank(king);
    auto reset = [&](const Board& pos) {
        auto saved = budget;
        start(pos,saved.limits,false,rules);
        budget = saved;
        budget.new_pass();
        weigh_flights = false;
    };
    auto remember = [&](const Board& pos, std::uint16_t code) {
        if (!plan) return;
        MoveList moves;
        pos.generate(Defend,moves);
        // Dominance can give a disproof without a usable hash move.
        // Replay recovers the legal reply if the hint is absent.
        if (Move m = moves.find(code)) plan->replies.push_back({pos,m});
    };
    auto trial = [&](const Board& pos, int n) {
        return scout(pos,Defend,0,Strategy::Escape,n,Inf,0,1,32);
    };
    auto escape = [&](auto&& self, const Board& pos, int depth, bool pawn_drop) -> Move {
        struct Flight { Move move; int priority; };
        MoveList moves;
        pos.generate(Defend,moves);
        std::vector<Flight> candidates;
        for (Move d : moves) {
            if (d.before!=King) {
                // A distant piece can end a series of sacrifices
                // without walking the king into the next file of checks.
                if (pawn_drop && d.capture==Pawn) candidates.push_back({d,260});
                continue;
            }
            int advance = rank(d.to())-rank(d.from());
            int priority;
            if (pawn_drop) {
                // Follow a file of sacrifices, preferring to stay one
                // file off the edge where the king can still turn.
                int rim = std::min(file(d.to()),8-file(d.to()));
                priority = 80*advance+(d.capture ? 40 : 0)+(rim==1 ? (central ? 16 : 54) : rim);
            } else {
                Board b = pos;
                b.play(Defend,d);
                MoveList checks;
                b.generate(Attack,checks);
                int board = int(std::count_if(checks.begin(),checks.end(),
                                               [](Move m) { return !m.is_drop(); }));
                priority = (contacts && depth ? 9 : 7)*advance-10*board-2*checks.size;
                if (d.capture && d.capture!=Pawn)
                    priority += depth==1 || (contacts && depth) ? 60 : 8;
            }
            candidates.push_back({d,priority});
        }
        std::stable_sort(candidates.begin(),candidates.end(),[](Flight a, Flight b) {
            return a.priority>b.priority;
        });
        auto refuted = [&](const Board& b) {
            MoveList checks;
            b.generate(Attack,checks);
            if (checks.size>39) return false;
            reset(b);
            std::vector<Move> pending;
            for (Move x : checks) {
                Board q = b;
                q.play(Attack,x);
                bool pawn = x.is_drop() && x.before==Pawn;
                int n = pawn ? 880'000 : !depth && x.promotes() ? 1'250'000 :
                        !central ? 13'800'000 : contacts && depth>=3 ? 8'600'000 : 12'600'000;
                auto v = trial(q,n);
                if (v.mate()) return false;
                if (v.nomate()) remember(q,v.best);
                else if (pending.size()<2 || pawn) pending.push_back(x);
                else return false;
            }
            for (Move x : pending) {
                Board q = b;
                q.play(Attack,x);
                // A pawn chase can branch into consecutive sacrifices
                // with golds or silvers. The same flight can be tried
                // in both branches, but each hand needs its own proof.
                bool contact = contacts && depth<4 && x.is_drop() &&
                               (x.before==Gold || x.before==Silver);
                if (depth<5 && (x.before==Pawn || !depth || contact)) {
                    if (Move reply = self(self,q,depth+1,x.is_drop() && x.before==Pawn)) {
                        remember(q,reply.code);
                        continue;
                    }
                }
                reset(q);
                auto v = trial(q,contacts && depth>=3 ? 19'600'000 : 36'500'000);
                if (!v.nomate()) return false;
                remember(q,v.best);
            }
            return true;
        };
        for (auto [d,priority] : candidates) {
            Board b = pos;
            b.play(Defend,d);
            auto saved = plan ? plan->replies.size() : 0;
            if (refuted(b)) return d;
            if (plan) plan->replies.resize(saved);
        }
        return {};
    };
    Move result{};
    try_nodes(240'000'000,[&] { result = escape(escape,root,0,false); });
    reset(root);
    if (plan) {
        plan->pawn_chase = bool(result);
        if (!result) plan->replies.clear();
    }
    return result;
}

// A contact check on an open board can leave several ways to chase
// the king with pawns. A recapture which looks best against one drop
// may be the most costly reply to another. Give each surviving flight
// its own search, without the prefix or estimates from a previous one.
// This runs only in a private engine. Resetting its tables preserves
// the caller's totals, deadline, observer and enclosing node limits.
Move Solver::Impl::split_flights(const Board& root, int effort, EscapePlan* plan) {
    assert(!joint && !history.restricted());
    int king = root.king[Defend];
    // On the central files, a checker behind the king may be safe for
    // just one tempo. Look for a closed set with and without that man
    // before spending the whole trial on one of the possible flights.
    const Bits checkers = root.checkers(Defend);
    if (number(root.hand[Attack],Pawn)>=4 && rank(king)<=2 &&
        file(king)>=2 && file(king)<=6 && checkers && !many(checkers) &&
        (checkers & table::step[King][king]) && rank(first(checkers))<rank(king) &&
        (root.at(first(checkers))==Silver || root.at(first(checkers))==Gold)) {
        EscapeSet set{*this,0,plan ? &plan->replies : nullptr};
        Move escaped{};
        try_nodes(280'000'000,[&] { escaped = set.start_chase(root,first(checkers)); });
        if (escaped) return escaped;
        auto saved = budget;
        start(root,saved.limits,false,rules);
        budget = saved;
        budget.new_pass();
        if (plan) plan->replies.clear();
    }
    if (number(root.hand[Attack],Pawn)>=4 && rank(king)<=2 &&
        file(king)>0 && file(king)<8 && (root.checkers(Defend)&table::step[King][king])) {
        if (Move d = pawn_chase_flight(root,plan)) return d;
    }
    auto reset = [&](const Board& b) {
        auto saved = budget;
        start(b,saved.limits,false,rules);
        budget = saved;
        budget.new_pass();
    };
    auto trial = [&](const Board& b, Side turn, int allowance) {
        reset(b);
        if (turn==Defend)
            return scout(b,turn,0,Strategy::Escape,allowance,Inf,0,3,512);
        weigh_flights = b.side[Attack] && nonpawn_count(b.hand[Attack])>=2;
        return scout(b,turn,0,Strategy::Tactical,allowance,Inf,0,1,8);
    };
    auto hold = [&](const Board& pos, bool pawn, auto&& finish) -> Move {
        struct Flight { Move move; int priority; };
        MoveList replies;
        pos.generate(Defend,replies);
        std::vector<Flight> flights;
        const int k = pos.king[Defend];
        for (Move d : replies) {
            Board r = pos;
            r.play(Defend,d);
            auto v = trial(r,Attack,43'000);
            if (v.nomate()) return d;
            if (v.mate()) continue;
            int weight = d.capture ? -10 : 0;
            if (d.before==King) {
                weight += 5 - std::abs(file(d.to())-4);
                if (pawn && rank(d.to())>rank(k)) weight += 80;
                if (file(d.to())!=file(k)) weight += 2;
            }
            flights.push_back({d,weight});
        }
        std::stable_sort(flights.begin(),flights.end(),[](auto a,auto b) {
            return a.priority>b.priority;
        });
        if (flights.size()>8) flights.resize(8);
        return finish(flights);
    };
    // Prove every check separately. Only the root replies need to
    // survive for a subsequent physical replay of the whole strategy.
    auto refuted = [&](const Board& b) {
        MoveList checks;
        b.generate(Attack,checks);
        if (checks.size>39) return false;
        auto record = [&](const Board& pos, std::uint16_t code) {
            if (!plan) return;
            MoveList replies;
            pos.generate(Defend,replies);
            if (Move d = replies.find(code)) plan->replies.push_back({pos,d});
        };
        std::vector<Move> pending;
        for (Move x : checks) {
            Board q = b;
            q.play(Attack,x);
            auto v = trial(q,Defend,110'000);
            if (v.mate()) return false;
            if (v.nomate()) record(q,v.best);
            else pending.push_back(x);
        }
        if (pending.size()>27) return false;
        std::stable_partition(pending.begin(),pending.end(),[](Move x) { return x.before==Pawn; });
        for (Move x : pending) {
            Board q = b;
            q.play(Attack,x);
            if (x.before!=Pawn) {
                auto v = trial(q,Defend,5'100'000);
                if (v.mate()) return false;
                if (v.nomate()) {
                    record(q,v.best);
                    continue;
                }
            }
            Move d = hold(q,x.before==Pawn,[&](auto& candidates) {
                for (auto c : candidates) {
                    Board r = q;
                    r.play(Defend,c.move);
                    if (trial(r,Attack,19'900'000).nomate()) return c.move;
                }
                return Move{};
            });
            if (!d) return false;
            if (plan) plan->replies.push_back({q,d});
        }
        return true;
    };
    Move escape{};
    try_nodes(effort,[&] {
        escape = hold(root,false,[&](auto& candidates) {
            for (auto& c : candidates) {
                Board r = root;
                r.play(Defend,c.move);
                auto v = trial(r,Attack,1'280'000);
                if (v.nomate()) return c.move;
                if (v.mate()) c.move = {};
            }
            for (auto c : candidates) {
                if (!c.move) continue;
                Board r = root;
                r.play(Defend,c.move);
                if (plan) plan->replies.clear();
                if (refuted(r)) return c.move;
            }
            return Move{};
        });
    });
    reset(root);
    if (plan && !escape) plan->replies.clear();
    return escape;
}

// Keep both the hypotheses and their table private until all obligations
// close. A failed attempt cannot alter the ordinary DFPN result or its
// history. On success retain the table just long enough for proof replay.
std::unique_ptr<Solver::Impl> Solver::Impl::escape_root(const Board& root, Side turn,
                                                        int effort, EscapePlan& plan, Value& v,
                                                        const History::Node* parent) {
    assert(effort>0);
    auto trial = std::make_unique<Impl>(int(std::min<std::size_t>(
        64,table.maximum*sizeof(Bucket)>>20)));
    trial->start(root,budget.limits);
    TrialBudget charge(budget,trial->budget);
    auto attempt = [&](Board pos, Move reply) {
        if (reply) pos.play(Defend,reply);
        plan.replies.clear();
        EscapeSet set{*trial,0,&plan.replies};
        if (!set.closes(pos,{},parent)) return false;
        v = Value::lose(root.hand[Attack]);
        v.best = reply.code;
        return true;
    };
    bool closed = false;
    if (!trial->try_nodes(effort,[&] {
        if (turn==Attack) {
            closed = attempt(root,{});
            return;
        }
        if (many_drops(root)) {
            if (Move d = trial->split_flights(root,80'000'000,&plan)) {
                v = Value::lose(root.hand[Attack]);
                v.best = d.code;
                closed = true;
                return;
            }
        }
        MoveList moves;
        root.generate(Defend,moves);
        for (Move d : moves) {
            if (attempt(root,d)) { closed = true; return; }
        }
    }) || !closed) return {};
    plan.prefix = &history;
    std::sort(plan.replies.begin(),plan.replies.end(),[](const EscapePoint& a, const EscapePoint& b) {
        return a.position.key<b.position.key;
    });
    return trial;
}

bool Solver::Impl::escape_set_trial(const Board& b, Move skip, int effort,
                                    const History::Node* parent) {
    const int mb = int(std::min<std::size_t>(64,table.maximum*sizeof(Bucket)>>20));
    auto trial = std::make_unique<Impl>(mb);
    trial->start(b,budget.limits);
    TrialBudget charge(budget,trial->budget);
    EscapeSet set{*trial};
    bool closed = false;
    if (!trial->try_nodes(effort,[&] { closed = set.closes(b,skip,parent); })) return false;
    if (closed && skip && !parent && !set.rook_seen) {
        for (int i=0; i<set.used; ++i) {
            const auto& n = trial->history.nodes[i];
            lance_bound.positions.push_back({n.key,n.hand});
        }
    }
    return closed;
}

// A king capture can restore a previous position with one pawn less
// in hand. That is NOT a forbidden return. Split the following checks
// using a private table without any assumptions about the main line.
// Because there is no skipped check, closure is a physical disproof.
bool Solver::Impl::escape_after_capture(const Board& b) {
    MoveList replies;
    const Bits checkers = b.checkers(Defend);
    b.generate(Defend,replies);
    for (Move d : replies) {
        if (d.before!=King || !(checkers & bit(d.to()))) continue;
        Board q = b;
        q.play(Defend,d);
        return escape_set_trial(q,{},125'000'000);
    }
    return false;
}

// If a long diagonal check offers many blocks, try the capture by
// a promoted pawn in isolation. A second possibility is that the same
// tokin can keep interposing on two successive squares of the ray.
// A check can come back on that diagonal with a different hand. Allow
// a speculative return to the previous attack, then require a complete
// physical disproof, with NO predecessor forbidden, before using it.
Move Solver::Impl::distant_escape(const Board& b, StateKey parent) {
    if (number(b.hand[Attack],Pawn)<2 || nonpawn_count(b.hand[Attack]) ||
        count(b.occupied)<26 || tried_escapes.size()>=128 || history.watch)
        return {};
    const Bits checkers = b.checkers(Defend);
    if (!checkers || many(checkers) || b.at(first(checkers))!=Horse) return {};
    const int k = b.king[Defend];
    if (distance(k,first(checkers))<4) return {};
    MoveList replies;
    b.generate(Defend,replies);
    if (replies.size<12) return {};
    Move capture{}, block{};
    for (Move d : replies) {
        if (d.before!=Tokin) continue;
        if (d.capture) capture = d;
        if (!d.interposes()) continue;
        for (Move other : replies)
            if (d.from()==other.from() && other.interposes() &&
                distance(k,d.to())>distance(k,other.to())) block = d;
    }
    if (!capture && !block) return {};
    const auto left = budget.limits.nodes;
    if (left && left<budget.stats.nodes+(capture ? 8'000'000 : 120'000'000)) return {};
    for (auto tried : tried_escapes)
        if (tried.key==b.key && tried.hand==b.hand[Attack]) return {};
    tried_escapes.push_back({b.key,b.hand[Attack]});
    if (capture) {
        Board child = b;
        child.play(Defend,capture);
        auto trial = std::make_unique<Impl>(32);
        trial->start(child,budget.limits);
        TrialBudget charge(budget,trial->budget);
        bool lost = false;
        if (trial->try_nodes(18'000'000,[&] {
                lost = trial->initial_proof(child,Attack).nomate();
            }) && lost) return capture;
        return {};
    }
    Board child = b;
    child.play(Defend,block);
    History::Node anchor{parent.key,parent.hand,0};
    EscapePlan plan;
    Value loss;
    auto trial = escape_root(child,Attack,218'000'000,plan,loss,&anchor);
    if (!trial) return {};
    const auto empty = std::make_unique<History>();
    plan.prefix = empty.get();
    // Close a cycle through this same checked position by taking
    // exactly the same legal reply, even if it was not in the table.
    plan.replies.insert(std::lower_bound(plan.replies.begin(),plan.replies.end(),b.key,
                         [](const EscapePoint& p, Key key) { return p.position.key<key; }),{b,block});
    loss.best = block.code;
    TrialBudget charge(budget,trial->budget);
    try {
        if (trial->try_nodes(96'000'000,[&] {
            trial->replay_escape(b,Defend,loss,plan);
        })) {
            return block;
        }
    } catch (Stop stop) {
        if (std::string_view(stop.reason)!="inconsistent proof") throw;
    }
    return {};
}

// The king can step aside and take the pawn if it advances. Even if
// that restores the board, the hands have changed. Try proving an
// escape after the sidestep, including the promotion and every other
// check. Only a joint lower bound can assume a return to the parent.
Move Solver::Impl::pawn_escape(const Board& b, bool test_return, const History::Node* parent) {
    const int k = b.king[Defend];
    if (k>=72 || b.at(k+9)!=Pawn || !(b.side[Attack]&bit(k+9))) return {};
    MoveList replies;
    b.generate(Defend,replies);
    for (Move d : replies) {
        if (d.before!=King || d.capture) continue;
        Board next = b;
        next.play(Defend,d);
        if (test_return) {
            if (rank(d.to())!=rank(k)) continue;
            MoveList checks;
            next.generate(Attack,checks);
            Move promote = checks.find(Move(k+9,k,Pawn,0,true).code);
            if (!promote) continue;
            Board q = next;
            q.play(Attack,promote);
            MoveList captures;
            q.generate(Defend,captures);
            if (!captures.find(Move(d.to(),k,King,Tokin).code)) continue;
        } else {
            // An earlier scout may already have solved some flights
            // under the prefix. Only use it to skip poor candidates.
            if (scout(next,Attack,0,Strategy::Escape,20'000,Inf,0,3,512).mate()) continue;
        }
        next.key ^= history.salt;
        const Key id = next.key ^ (parent ? parent->key*History::multiplier : 0);
        for (auto tried : tried_escapes) {
            if (tried.key==id && tried.hand==next.hand[Attack]) return {};
        }
        if (tried_escapes.size()>=128) return {};
        if (escape_set_trial(next,{},198'000'000,parent)) return d;
        tried_escapes.push_back({id,next.hand[Attack]});
        break;
    }
    return {};
}

// If a flight leaves several checks which go straight back to the
// prefix, split the remaining checks. A difficult last pawn check can
// admit a physical escape even when the flight itself doesn't. Never
// store this conditional result as a disproof of the original board.
bool Solver::Impl::refute_after_flight(const Board& b) {
    assert(history.end>=0 && !joint && !history.watch);
    MoveList replies;
    b.generate(Defend,replies);
    for (Move d : replies) {
        if (d.before!=King || d.capture) continue;
        Board next = b;
        next.play(Defend,d);
        MoveList checks;
        next.generate(Attack,checks);
        auto back = [&](Move x) {
            return history.banned(position_key(next.key_after(Attack,x),Defend),
                                  next.hand_after(Attack,x));
        };
        if (std::count_if(checks.begin(),checks.end(),back)<2) continue;
        Move pending{};
        for (Move x : checks) {
            if (back(x)) continue;
            Board q = next;
            q.play(Attack,x);
            auto v = scout(q,Defend,0,Strategy::Escape,200'000,Inf,0,3,512);
            if (v.nomate()) continue;
            if (v.mate() || pending || !x.is_drop() || x.before!=Pawn) return false;
            pending = x;
        }
        if (!pending) return true;
        next.play(Attack,pending);
        return bool(pawn_escape(next,false));
    }
    return false;
}

bool Solver::Impl::force_check(const Board& b, std::span<const Move> line, int at, int value) {
    assert(!joint && !history.restricted() && !history.watch &&
           !replaying && retraced.empty() && rules!=Rules::Legal);
    Move main = line.front();
    if (!lance_bound.preceding.empty() && before_exchange(b,line,value)) return true;
    if (!lance_exchange(b,main)) return before_rook_loss(b,main,value);

    // We need a lower bound in the attacker's easier game. Any shorter
    // proof after another check could be followed against the physical
    // refutation: take a free block for real, retaining at least as many
    // resources. A return then reaches a covered hand with no greater
    // score and a shorter physical proof. The remaining possibility is
    // the prescribed check itself. Bound it independently in that game,
    // allowing no assumptions about earlier, unproved diagrams.
    LineProof group{at,at,at,value+score(at)};
    bool held = false;
    const bool short_line = value<score(32);
    if (!try_nodes(short_line ? 20'000 : 4'000'000,[&] {
        struct Reset { Impl& e; ~Reset() { e.joint = nullptr; } } reset{*this};
        joint = &group;
        Board q = b;
        q.play(Attack,main);
        held = !can(q,Defend,value-3,0);
    }) || !held || group.first!=at) return false;
    int effort = short_line ? 80'000 : 2'000'000'000;
    lance_bound.positions.clear();
    lance_bound.preceding.clear();
    lance_bound.score = value;
    bool closed = escape_set_trial(b,main,effort);
    if (closed && forced_checks.size()<128) forced_checks.push_back({b,main});
    return closed;
}
}  // namespace tsume
