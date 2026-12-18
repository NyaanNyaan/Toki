#include "route.hpp"
#include <bitset>

namespace tsume::search {
namespace {
using Line = std::vector<Move>;
using View = std::span<const Move>;

unsigned move_pair(Move a, Move b) {
    return unsigned(a.code)<<16 | b.code;
}

// Infer an exchange from a short scout. A close bishop check, a
// capture along the diagonal and a return check can remove one pawn.
// Restore the checking pieces, then lure another defender onto the ray.
// Only the legal moves from the original position form the proposal.
struct Diagonal {
    Board b;
    Budget& budget;
    Line path;
    std::bitset<1<<15> allowed[2];
    std::unordered_set<unsigned> pairs;
    int king, step, near;
    View checks;

    Diagonal(const Board& root, Budget& work) : b(root), budget(work) {}

    bool play(Move hint) {
        if (path.size()>=MaxPly-1) return false;
        Side turn = Side(path.size()&1);
        budget.visit(0);
        MoveList list;
        b.generate(turn,list);
        Move m = list.find(hint.code);
        if (!m) return false;
        b.play(turn,m);
        path.push_back(m);
        return true;
    }

    // Away from the bishop exchange reuse the observed rook, lance
    // and pawn drops and their order. Near the king allow new blocks.
    bool restore(Key goal, Hand hand) {
        auto expand = [&](RouteStep state, auto push) {
            auto [q,side,depth,last,prev] = state;
            MoveList legal;
            q.generate(side,legal);
            bool active = q.cell[near]==piece(Attack,Bishop);
            for (Move m : legal) {
                bool known = allowed[side][m.code];
                if (side==Attack) {
                    if (m.before==Lance || m.before==Pawn) {
                        bool local = active && m.before==Lance && distance(m.to(),q.king[Defend])<=2
                                     && (m.is_drop() || m.capture==Pawn);
                        if (!known && !local) continue;
                    } else if (m.before==Bishop) {
                        if (m.from()!=near || m.to()!=king) continue;
                    } else if (!known || raw(m.before)!=Rook) continue;
                } else if (m.before==King) {
                    if (!known && !(m.to()==last.to() && m.capture) &&
                        !(active && distance(m.to(),king)<=2)) continue;
                } else if (m.is_drop()) {
                    bool slider = (m.before==Lance || m.before==Bishop || m.before==Rook) &&
                        (allowed[Defend][Move::drop(Lance,m.to()).code] ||
                         allowed[Defend][Move::drop(Bishop,m.to()).code]);
                    if (!known && !(active && m.before==Pawn) && !slider) continue;
                } else continue;
                if (!active && m.is_drop() &&
                    (last.is_drop() || (last.before==King && allowed[Defend][last.code])) &&
                    !pairs.contains(move_pair(last,m))) continue;
                push(m);
            }
        };
        auto line = route(b,goal,hand,4096,64,budget,expand);
        if (line.empty()) return false;
        for (Move m : line) if (!play(m)) return false;
        return true;
    }

    bool remove_pawn(int sq) {
        Key goal = b.key ^ table::zobrist[b.cell[sq]][sq];
        Hand hand = b.hand[Attack];
        for (int i=0; i<6; ++i) {
            Move m = checks[i];
            if (i==2) m = Move(near,sq,Bishop,b.at(sq));
            if (i==4) m = Move(sq,near,Bishop,0);
            if (!play(m)) return false;
        }
        return restore(goal,hand);
    }

    // A distant check can induce a pawn block, BxP, +PxB. Seek a
    // return to the original diagram with only the tokin relocated.
    bool lure(int& last, int& period) {
        struct Try { Move a,d,t,r; int score; };
        Try best{};
        MoveList list;
        b.generate(Attack,list);
        for (Move a : list) {
            if (!a.is_drop() || a.before!=Bishop) continue;
            int dist = distance(a.to(),king);
            if (dist<3 || a.to()!=king+step*dist) continue;
            Board q = b;
            q.play(Attack,a);
            MoveList replies;
            q.generate(Defend,replies);
            bool safe = true;
            for (Move d : replies) if (d.to()==a.to() && d.capture) safe = false;
            if (!safe) continue;
            for (Move d : replies) {
                if (!d.is_drop() || d.before!=Pawn) continue;
                Board v = q;
                v.play(Defend,d);
                MoveList moves;
                v.generate(Attack,moves);
                Move t = moves.find(Move(a.to(),d.to(),Bishop,Pawn).code);
                if (!t) continue;
                v.play(Attack,t);
                v.generate(Defend,moves);
                for (Move r : moves) {
                    if (r.to()!=d.to() || r.before!=Tokin || !r.capture) continue;
                    int score = 100*distance(d.to(),king)-10*distance(a.to(),d.to())
                              + int(rank(r.to())>rank(r.from()));
                    if (score>best.score) best = {a,d,t,r,score};
                }
            }
        }
        if (!best.score) return false;
        auto [a,d,t,r,score] = best;
        Key goal = b.key_after(Defend,Move(r.from(),r.to(),Tokin,0));
        Hand hand = b.hand[Attack];
        if (!play(a) || !play(d) || !play(t) || !play(r)) return false;
        if (last) period = (int(path.size())-last)/2;
        last = int(path.size());
        return restore(goal,hand);
    }

    Line project(View input, int& period) {
        int n = int(input.size())-6;
        for (int i=0; i<n; ++i) {
            Move m = input[i];
            if (i+32>=n) {
                allowed[i&1].set(m.code);
                if (i) pairs.insert(move_pair(input[i-1],m));
            }
            if (!play(m)) return {};
        }
        checks = input.last(6);
        near = checks.front().to();
        king = b.king[Defend];
        step = near-king;
        if (distance(near,king)!=1 || (std::abs(step)!=10 && std::abs(step)!=8)) return {};
        int last = 0, lures = 0, span = 0;
        for (int lap=0; lap<24; ++lap) {
            int sq = king+2*step;
            auto on_ray = [&] { return unsigned(sq)<81 && king+distance(king,sq)*step==sq; };
            while (on_ray() && !b.cell[sq]) sq += step;
            if (on_ray() && (b.cell[sq]==piece(Defend,Tokin) || b.cell[sq]==piece(Defend,Pawn))) {
                if (!remove_pawn(sq)) break;
            } else {
                bool again = lure(last,span);
                if (!again) break;
                ++lures;
            }
        }
        // The last circuit can change after the diagonal is cleared.
        // Let the solver choose the continuation after the recapture.
        if (lures<4 || last<260) return {};
        path.resize(last);
        period = span;
        return std::move(path);
    }
};
} // namespace

bool new_diagonal(View prefix, std::vector<Key>& tried) {
    if (prefix.size()<22 || prefix.size()%2) return false;
    auto end = prefix.last(6);
    Move a = end[0], take = end[2], back = end[4];
    if (!a.is_drop() || a.before!=Bishop || take.from()!=a.to() || take.promotes() ||
        (take.capture!=Tokin && take.capture!=Pawn) || back.from()!=take.to() ||
        back.to()!=a.to() || back.promotes()) return false;
    int rooks = 0;
    Key h = 0;
    for (Move m : prefix) {
        if (m.is_drop() && m.before==Rook) ++rooks;
        h = h*0xf1debcea2eef369bULL+m.code;
    }
    if (rooks<3 || std::find(tried.begin(),tried.end(),h)!=tried.end()) return false;
    tried.push_back(h);
    return true;
}

Line extend_diagonal(const Board& root, View prefix, int& period, Budget& budget) {
    return Diagonal(root,budget).project(prefix,period);
}

Line diagonal_cycle(const Board& root, View path, int& period,
                    std::vector<Key>& tried, Budget& budget) {
    for (int n=22; n<=int(path.size()); n+=2) {
        auto prefix = path.first(n);
        if (!new_diagonal(prefix,tried)) continue;
        auto line = extend_diagonal(root,prefix,period,budget);
        if (!line.empty()) return line;
        if (tried.size()>=8) break;
    }
    return {};
}

bool bishop_block(std::span<const LinePoint> line, int i) {
    if (i<1 || i+2>=int(line.size())) return false;
    Move a = line[i-1].move, d = line[i].move;
    Move t = line[i+1].move, r = line[i+2].move;
    return a.is_drop() && a.before==Bishop && d.is_drop() && d.before==Pawn &&
           t.from()==a.to() && t.to()==d.to() && r.before==Tokin && r.to()==t.to();
}
} // namespace tsume::search

namespace tsume {
using namespace search;

// A branch guide starts after the check. Recover the original
// bishop ray, allowing one check-reply pair before the capture.
// A reordered guide is used only if legal and back at the original
// position. Its interpositions still require ordinary proofs.
bool Solver::Impl::start_diagonal(const Board& b, std::span<const LinePoint> hint) {
    if (hint.size()<6 || !hint[0].move.is_drop() || hint[0].move.before!=Pawn) return false;
    for (int at : {1,3}) {
        Move t = hint[at].move;
        if (t.before!=Bishop || t.is_drop() || t.capture!=Pawn || t.to()!=hint[0].move.to() ||
            hint[at+1].move.before!=Tokin || b.cell[t.from()]!=piece(Attack,Bishop)) continue;
        // Undo only a hypothetical drop to compute the material and
        // board key used to detect the period. Search starts at b.
        Move drop = Move::drop(Bishop,t.from());
        Board before = b;
        before.undo(Attack,drop);
        std::vector<LinePoint> line;
        line.reserve(hint.size()+1);
        line.push_back({position_key(before.key,Attack),before.hand[Attack],drop});
        Board cur = b;
        auto append = [&](int j) {
            Side side = Side(line.size()&1);
            MoveList legal;
            cur.generate(side,legal);
            Move m = legal.find(hint[j].move.code);
            if (!m) return false;
            line.push_back({position_key(cur.key,side),cur.hand[Attack],m});
            cur.play(side,m);
            return true;
        };
        if (!append(0) || !append(at) || !append(at+1) ||
            (at==3 && (!append(1) || !append(2)))) continue;
        if (position_key(cur.key,Attack)!=hint[at+2].key ||
            cur.hand[Attack]!=hint[at+2].hand || !bishop_block(line,1)) continue;
        line.insert(line.end(),hint.begin()+at+2,hint.end());
        seed_diagonal_pair(b,line,1);
        return raw_value(b,Defend).solved();
    }
    return false;
}

// A later circuit has fewer guards. Prove it first to avoid
// starting again for every possible order of captures.
void Solver::Impl::seed_diagonal_pair(const Board& b, std::span<const LinePoint> line, int i) {
    for (int j=i+2; j<int(line.size()) && j<i+200; j+=2) {
        if (!bishop_block(line,j)) continue;
        Board next = b;
        for (int k=i; k<j; ++k) next.play((k-i)&1 ? Attack : Defend,line[k].move);
        seed_diagonal(next,line,j);
        break;
    }
    seed_diagonal(b,line,i);
    // The last probe can expire with nearly every child proved.
    if (!raw_value(b,Defend).solved())
        scout(b,Defend,0,Strategy::Retry,18'000'000,Inf,0,1);
}

// A distant bishop check often has dozens of blocks but each circuit
// removes one guard. Orders removing the same subset reconverge. Give
// the search table a chance to prove those smaller subproblems first.
// The set below only suppresses duplicate proposals. Scout results and
// normal legal move generation are the sole authority on all replies.
void Solver::Impl::seed_diagonal(const Board& b, std::span<const LinePoint> line, int i) {
    int size = int(line.size());
    if (i+12>=size || !bishop_block(line,i)) return;
    Move a = line[i-1].move, take = line[i+1].move, recapture = line[i+2].move;
    int king = b.king[Defend], far = distance(a.to(),king);
    if (far<2) return;
    int step = (a.to()-king)/far;
    Key goal = line[i-1].key ^ table::zobrist[piece(Defend,Tokin)][recapture.from()];
    int end = -1, cross = -1;
    for (int j=i+3; j<size && j<i+200; j+=2) {
        Move m = line[j].move;
        if (j+2<size && m.before==Bishop && m.capture==Tokin && m.to()==take.to() &&
            line[j+2].move.from()==take.to()) cross = j;
        if (line[j].key==goal && line[j].hand==line[i-1].hand) {
            end = j;
            break;
        }
    }
    if (cross<0 || cross+2>=end) return;

    // An extra lance in reserve allows longer exchange sequences.
    bool lance = number(b.hand[Attack],Lance)>0;
    int levels = lance ? 10 : 9, min_distance = lance ? 3 : 2;
    int probe = lance ? 2048 : 4096, limit = lance ? 800'000 : 240'000;
    // A rook still in reserve can transpose with the bishop drop in
    // several different orders. Allow for these additional variations
    // when constructing a strategy for all the blocks together.
    const bool rook = archive.enabled && number(b.hand[Attack],Rook);
    auto stop = budget.stats.nodes+(rook ? 144'000'000 : lance ? 90'000'000 : 72'000'000);
    std::unordered_set<Key> seen;
    auto solve = [&](Board& q, Side s, int effort) {
        auto v = raw_value(q,s);
        if (!v.solved() && budget.stats.nodes<stop)
            v = scout(q,s,0,Strategy::Retry,effort,Inf,0,1);
        return v;
    };
    auto visit = [&](auto& self, Board q, Move check, int depth) -> void {
        if (budget.stats.nodes>=stop || raw_value(q,Defend).solved() ||
            !seen.insert(q.key).second) return;
        MoveList all;
        q.generate(Defend,all);
        std::stable_sort(all.begin(),all.end(),[&](Move x, Move y) {
            if (x.is_drop()!=y.is_drop()) return x.is_drop();
            return distance(x.to(),king)<distance(y.to(),king);
        });
        for (Move block : all) {
            if (budget.stats.nodes>=stop) break;
            if (!(block.before==Pawn && block.is_drop()) &&
                !(block.interposes() && block.before==Tokin)) continue;
            if (distance(block.to(),king)<min_distance) continue;
            Board near = q;
            near.play(Defend,block);
            if (solve(near,Attack,probe).solved()) continue;
            MoveList list;
            near.generate(Attack,list);
            Move t = list.find(Move(check.to(),block.to(),Bishop,block.before).code);
            if (!t) continue;
            Board after = near;
            after.play(Attack,t);
            if (solve(after,Defend,probe).solved()) continue;
            MoveList replies;
            after.generate(Defend,replies);
            for (Move r : replies) {
                if (budget.stats.nodes>=stop) break;
                if (r.before!=Tokin || r.to()!=t.to() || !r.capture) continue;
                Board cur = after;
                cur.play(Defend,r);
                if (solve(cur,Attack,probe).solved()) continue;
                // Replay the circuit, adapting both legs of the bishop
                // excursion to the new capture square. Validate every move.
                std::vector<Board> path;
                path.reserve(end-i-2);
                path.push_back(cur);
                bool ok = true;
                for (int j=i+3; j<end; ++j) {
                    Side side = Side((j-i+1)&1);
                    budget.visit(0);
                    Move m = line[j].move;
                    if (j==cross) m = Move(m.from(),r.to(),Bishop,Tokin);
                    if (j==cross+2) m = Move(r.to(),m.to(),Bishop,0);
                    cur.generate(side,list);
                    m = list.find(m.code);
                    if (!m) { ok = false; break; }
                    cur.play(side,m);
                    path.push_back(cur);
                    if (raw_value(cur,other(side)).mate()) break;
                }
                if (!ok) continue;
                if (depth<levels && int(path.size())==end-i-2 && !raw_value(cur,Attack).mate()) {
                    cur.generate(Attack,list);
                    Move next{};
                    for (Move drop : list) {
                        int dist = distance(drop.to(),king);
                        if (drop.before!=Bishop || !drop.is_drop() || dist<3 ||
                            drop.to()!=king+step*dist || dist>far) continue;
                        if (!cur.attackers(drop.to()-step,Defend) || cur.attackers(drop.to(),Defend))
                            continue;
                        if (!next || dist>distance(next.to(),king)) next = drop;
                    }
                    if (next) {
                        Board tail = cur;
                        tail.play(Attack,next);
                        self(self,tail,next,depth+1);
                        solve(tail,Defend,limit);
                    }
                }
                for (int j=int(path.size())-1; j>=0; --j) {
                    if (!solve(path[j],Side(j&1),limit).mate()) break;
                }
            }
            auto v = solve(after,Defend,limit);
            solve(near,Attack,v.mate() ? 1024 : limit);
        }
        solve(q,Defend,limit);
    };
    visit(visit,b,a,0);
}

// After an exchange on a bishop ray several guards can capture on
// the same square. Move a later guard to the front, delaying each
// intervening guard by one circuit. Adapt both legs of the bishop
// excursion. All move codes are replaced by legal moves in resist_route.
void Solver::Impl::guard_orders(const Board& b, std::span<const Move> line, Move first) {
    int size = int(line.size());
    if (size<128 || rules==Rules::Legal || history.restricted() || !history.verified ||
        history.watch || joint || checking_retraces || !retraced.empty() ||
        replaying) return;
    auto repeats = [&](int i) {
        return i+5<size && line[i]==line[0] && line[i+1]==line[1] &&
               line[i+2].is_drop() && line[i+2].before==Bishop &&
               line[i+3].is_drop() && line[i+3].before==Pawn &&
               line[i+4].from()==line[i+2].to() && line[i+4].to()==line[i+3].to() &&
               line[i+5].before==Tokin && line[i+5].to()==line[i+4].to();
    };
    int cross = 0, period = 0;
    for (int j=6; j+5<size && j<200; j+=2) {
        Move m = line[j];
        if (m.before==Bishop && m.capture==Tokin && m.to()==line[4].to() &&
            line[j+2].from()==m.to()) cross = j;
        if (repeats(j)) { period = j; break; }
    }
    if (!cross || period<=cross+2 || !repeats(0)) return;
    Board after = b;
    after.play(Attack,first);
    MoveList replies;
    after.generate(Defend,replies);
    auto reaches = [&](int from, int to) {
        return bool(table::step[piece(Defend,Tokin)][from] & bit(to));
    };
    for (Move block : replies) {
        if (!block.is_drop() || block.before!=Pawn) continue;
        int x = block.to();
        for (int j=0; j+period+6<=size && repeats(j); j+=period) {
            if (!reaches(line[j+5].from(),x)) continue;
            std::vector<Move> plan(line.begin(),line.end());
            for (int i=period; i<=j; i+=period) {
                int from = line[i-period+5].from();
                int a = line[i+3].to(), d = line[i-period+3].to();
                // Near the end the last guard can be needed on a
                // nearer square. Preserve that destination if possible.
                if (distance(b.king[Defend],a)<distance(b.king[Defend],d) && reaches(from,a)) {
                    plan[i+5] = Move(from,a,Tokin,Bishop);
                } else {
                    for (int k : {2,3,4,5,cross,cross+2}) plan[i+k] = line[i-period+k];
                }
            }
            plan[2] = first;
            plan[3] = block;
            plan[4] = Move(first.to(),x,Bishop,Pawn);
            plan[5] = Move(line[j+5].from(),x,Tokin,Bishop);
            plan[cross] = Move(line[cross].from(),x,Bishop,Tokin);
            plan[cross+2] = Move(x,line[cross+2].to(),Bishop,0);
            std::rotate(plan.begin(),plan.begin()+2,plan.begin()+6);
            if (!try_nodes(26'000'000,[&] { resist_route(b,line,plan,j+period); })) break;
        }
    }
}
} // namespace tsume
