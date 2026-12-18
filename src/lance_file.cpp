#include "engine.hpp"
#include <algorithm>

namespace tsume::search {
namespace {
using Line = std::vector<Move>;
using View = std::span<const Move>;

// The king travels along a file. One direction trades lances, while
// the other gives up golds to advance a lance. At the ends, two horses
// can alternate checks by moving between adjacent diagonals.
struct LanceFile {
    Board b;
    Budget& budget;
    Line path;
    LanceFile(const Board& start, Budget& work) : b(start), budget(work) {}
    int axis = 0, dx = 1;
    int horse[2] = {None,None};
    int guard[2] = {None,None};
    Move take{};
    int king() const { return b.king[Defend]; }
    int row() const { return rank(king()); }
    int at(int y) const { return unsigned(y)<9 ? square(axis,y) : None; }

    int step(int from, int across, int along) const {
        int x = file(from)+dx*across, y = rank(from)+along;
        return unsigned(x)<9 && unsigned(y)<9 ? square(x,y) : None;
    }

    bool play(Move candidate) {
        if (path.size()+1>=MaxPly) return false;
        budget.visit(0);
        Side side = Side(path.size()&1);
        MoveList moves;
        b.generate(side,moves);
        Move m = moves.find(candidate.code);
        if (!m) return false;
        b.play(side,m);
        path.push_back(m);
        return true;
    }

    // The checking lance must remain two squares behind the king,
    // with a defender between them. Both hands change on every step.
    bool travel(int target) {
        if (unsigned(target)>6) return false;
        while (row()!=target) {
            int y = row(), h = king(), n = at(y+1), l = at(y+2);
            if (l==None || b.cell[l]!=piece(Attack,Lance)) return false;
            if (y<target) {
                if (!play(Move(l,n,Lance,b.at(n),y+1<=2)) || !play(Move(h,n,King,0)) ||
                    !play(Move::drop(Lance,at(y+3))) || !play(Move::drop(Lance,l))) return false;
            } else {
                if (!play(Move::drop(Gold,at(y-1))) || !play(Move(h,at(y-1),King,0)) ||
                    !play(Move(l,n,Lance,b.at(n))) || !play(Move::drop(Gold,h))) return false;
            }
        }
        return true;
    }

    // Match a horse with a tokin moving across the checking line.
    // On the way back the same guard must be free to move again.
    bool check(int id, int to = None, bool capture = false) {
        MoveList checks;
        b.generate(Attack,checks);
        for (Move m : checks) {
            if (m.before!=Horse || distance(m.from(),m.to())!=1 ||
                distance(m.to(),king())<=2 || (capture && !m.capture) ||
                (horse[id]!=None && m.from()!=horse[id]) || m.from()==horse[1-id] ||
                (to!=None && m.to()!=to)) continue;
            Board child = b;
            child.play(Attack,m);
            MoveList replies;
            child.generate(Defend,replies);
            for (Move d : replies) {
                if (d.before!=Tokin || !d.interposes() || rank(d.to())!=rank(d.from()) ||
                    d.from()==guard[1-id] || (guard[id]!=None && d.from()!=guard[id])) continue;
                if (!play(m) || !play(d)) return false;
                horse[id] = m.to();
                guard[id] = d.to();
                return true;
            }
        }
        return false;
    }

    // A dragon may stand on the horse's next square. Try to clear it
    // with a check, planning to take the interposition on returning.
    bool clear(int from, int contact) {
        if (from==None || b.cell[from]!=piece(Attack,Dragon)) return false;
        MoveList checks;
        b.generate(Attack,checks);
        for (Move m : checks) {
            if (m.from()!=from || m.to()!=step(from,1,-1) || m.capture || rank(m.to())!=row())
                continue;
            Board child = b;
            child.play(Attack,m);
            MoveList replies;
            child.generate(Defend,replies);
            Move block{};
            for (Move d : replies) if (d.interposes() && d.to()==contact) {
                if (!block || d.promotes()) block = d;
            }
            if (!block) continue;
            take = Move(m.to(),contact,Dragon,block.after());
            return play(m) && play(block);
        }
        return false;
    }

    // A second capture by the horse on that square can end the
    // sequence. Search for it via the remaining lance and short drops.
    bool finish(int depth) {
        if (!depth) return false;
        Side side = Side(path.size()&1);
        MoveList moves;
        b.generate(side,moves);
        if (side==Attack) {
            auto priority = [&](Move m) { return m.is_drop() ? distance(m.to(),take.to()) : 0; };
            std::stable_sort(moves.begin(),moves.end(),[&](Move a, Move b) {
                return priority(a)<priority(b);
            });
        }
        for (Move m : moves) {
            if (side==Attack) {
                if (m.before==Horse && m.to()==take.to() && m.capture) return play(m);
                if (!m.is_drop() && !(m.before==Lance && m.capture)) continue;
            } else if (!m.capture || (m.before!=King && m.capture!=Dragon)) continue;
            else if (m.before==King && rank(m.to())<row()) continue;
            Board save = b;
            auto n = path.size();
            if (!play(m)) continue;
            if (finish(depth-1)) return true;
            b = save;
            path.resize(n);
        }
        return false;
    }

    // A different interposition can leave the original guard free to
    // capture the dragon. Draw that guard away first. Keep the horse's
    // initial approach, then look for a checking sacrifice that clears
    // the rank again. This proposes one line, including the recapture.
    Line divert(Move dragon, Move guard_move, std::span<const LinePoint> rest) {
        axis = file(king());
        int bottom = row(), contact = guard_move.to();
        if (bottom<2 || bottom>6 || rank(contact)!=bottom || rank(dragon.to())!=bottom)
            return {};
        int approach = None;
        for (auto p : rest) {
            if (!play(p.move)) return {};
            if (p.move.before==Horse && (path.size()&1)) {
                approach = p.move.to();
                if (rank(approach)!=bottom || distance(approach,contact)+
                    distance(approach,dragon.to())!=distance(contact,dragon.to())) return {};
            } else if (approach!=None) break;
        }
        if (approach==None || (path.size()&1) || !travel(bottom-1)) return {};
        MoveList moves;
        b.generate(Attack,moves);
        for (Move m : moves) {
            if (m.from()!=approach || m.capture || rank(m.to())<=bottom) continue;
            Board next = b;
            next.play(Attack,m);
            MoveList replies;
            next.generate(Defend,replies);
            for (Move d : replies) {
                if (d.from()!=guard_move.from() || d.to()!=m.to()) continue;
                if (!play(m) || !play(d) || !travel(0) || !travel(bottom) ||
                    !play(Move(dragon.to(),contact,Dragon,b.at(contact)))) return {};
                return std::move(path);
            }
        }
        return {};
    }

    Line project(View prefix, int& period) {
        for (Move m : prefix) if (!play(m)) return {};
        axis = file(king());
        constexpr int top = 0, bottom = 8-2;
        if (!travel(bottom) || !check(0,None,true)) return {};
        dx = file(horse[0])>axis ? 1 : -1;
        int pivot[2] = {horse[0],step(horse[0],0,-1)};
        if (pivot[1]==None || !travel(bottom-1) || !check(0,pivot[1]) ||
            !travel(top) || !check(1)) return {};
        const int contact = path[path.size()-2].from();
        // The first horse moves out and back on one file. The other
        // walks down two rays and backtracks at the first friendly piece.
        auto advance = [&](int to) {
            if (to==None) return false;
            if (row()!=bottom) {
                int d = row()-top;
                if (unsigned(d)>1 || !travel(bottom-d) || !check(0,pivot[d])) return false;
            }
            return travel(row()==bottom ? top+1 : top) && check(1,to);
        };
        int interval = 0;
        for (;;) {
            int obstacle = None;
            int previous = 0;
            std::vector<int> visited{horse[1]};
            while (visited.size()<18) {
                int to = row()==top+1 ? step(horse[1],1,0) : step(horse[1],0,1);
                if (to==None || (b.side[Attack]&bit(to))) {
                    obstacle = to;
                    break;
                }
                if (!advance(to)) return {};
                visited.push_back(horse[1]);
                if (row()==top) {
                    if (previous) interval = (int(path.size())-previous)/2;
                    previous = int(path.size());
                }
            }
            if (visited.size()<2) return {};
            while (visited.size()>1) {
                visited.pop_back();
                if (!advance(visited.back())) return {};
            }
            if (!travel(bottom)) return {};
            if (take) {
                if (!interval || !play(take)) return {};
                finish(8);
                period = interval;
                return std::move(path);
            }
            if (!check(0,pivot[0]) || !clear(obstacle,contact)) return {};
        }
    }
};
}  // namespace

std::vector<Move> lance_file(const Board& root, View path, int& period,
                             std::vector<Key>& seen, Budget& budget) {
    for (int n=4; n<=int(path.size()) && seen.size()<6; n+=2) {
        Move block = path[n-1], lance = path[n-2];
        if (lance.before!=Lance || !lance.capture || !block.is_drop() || block.before!=Gold ||
            rank(block.to())>2 || block.to()+9!=lance.to()) continue;
        Key hash = 0;
        auto prefix = path.first(n);
        for (Move m : prefix) hash = hash*0xf1debcea2eef369bULL+m.code;
        if (std::find(seen.begin(),seen.end(),hash)!=seen.end()) continue;
        seen.push_back(hash);
        LanceFile relay(root,budget);
        auto line = relay.project(prefix,period);
        if (!line.empty()) return line;
    }
    return {};
}
}  // namespace tsume::search

namespace tsume {
using namespace search;

// Prove neighbouring replies from the end of a legal continuation. On
// an interposition by another tokin, the checking horse can take it and
// meet the original block from a different square. A change in promotion
// often persists until the interposing piece itself is taken.
void Solver::Impl::seed_file(const Board& b, std::span<const LinePoint> line, int i, int levels) {
    if (i<1 || i+24>=int(line.size())) return;
    Move check = line[i-1].move, main = line[i].move;
    if (!main.interposes()) return;
    bool horse = check.after()==Horse && main.before==Tokin;
    bool dragon = check.after()==Dragon && main.before==Silver;
    if (!horse && !dragon) return;
    MoveList replies;
    b.generate(Defend,replies);
    for (Move d : replies) {
        // A silver taking the horse breaks the circuit immediately.
        // Give the new attack its own thresholds before comparing it
        // with all the possible interpositions.
        if (horse && d.capture==Horse && raw(d.before)==Silver) {
            Board after = b;
            after.play(Defend,d);
            if (!raw_value(after,Attack).solved())
                scout(after,Attack,0,Strategy::Escape,18'000'000,Inf,0,2,32);
        }
        if (!d.interposes() || d==main) continue;
        if (horse && (d.before!=Tokin || d.to()==main.to() || d.from()==main.from())) continue;
        if (dragon && d.to()!=main.to()) continue;
        Board q = b;
        q.play(Defend,d);
        if (raw_value(q,Attack).solved()) continue;
        const bool divert = dragon && d.from()!=main.from();
        auto end = budget.stats.nodes + (divert ? 190'000'000 : horse ? 155'000'000 : 140'000'000);
        std::vector<Move> moves;
        if (divert) {
            LanceFile route(q,budget);
            moves = route.divert(check,main,line.subspan(i+1));
            q = route.b;
        } else {
            auto play = [&](Move candidate) {
                Side turn = Side(moves.size()&1);
                MoveList legal;
                budget.visit(0);
                q.generate(turn,legal);
                Move m = legal.find(candidate.code);
                if (!m) return false;
                q.play(turn,m);
                moves.push_back(m);
                return true;
            };
            if (horse && (!play(Move(check.to(),d.to(),Horse,d.after())) || !play(main))) continue;
            bool shifted = horse;
            for (auto p : line.subspan(i+1)) {
                Move m = p.move;
                if (shifted && !(moves.size()&1) && m.from()==check.to()) {
                    m = Move(d.to(),m.to(),m.before,m.capture,m.promotes());
                    shifted = false;
                }
                if (!play(m) || raw_value(q,Side(moves.size()&1)).mate()) break;
            }
        }
        int n = int(moves.size());
        if (n<12) continue;
        for (int j=n; j>=0; --j) {
            Side turn = Side(j&1);
            // A different block by one guard can expose another one
            // much later. A change of promotion adds no plies, while
            // taking a second tokin adds two. Only follow a matching
            // check in the actual line. All levels share the outer cap.
            if (levels && turn==Defend && !divert && budget.stats.nodes<end &&
                !raw_value(q,turn).solved()) {
                int at = i+1+j-(horse ? 2 : 0);
                int piece = horse ? Dragon : Horse;
                if (at>i && moves[j-1].after()==piece && moves[j-1]==line[at-1].move) {
                    auto start = budget.stats.nodes;
                    seed_file(q,line,at,levels-1);
                    end += budget.stats.nodes-start;
                }
            }
            auto v = raw_value(q,turn);
            if (!v.solved() && budget.stats.nodes<end)
                v = scout(q,turn,0,Strategy::Retry,std::min(30'000,int(end-budget.stats.nodes)),Inf);
            if (!v.solved() && budget.stats.nodes<end)
                v = scout(q,turn,0,Strategy::Escape,int(end-budget.stats.nodes),Inf,0,
                          divert ? 3 : 2,32);
            if (!v.mate() || !j) break;
            q.undo(other(turn),moves[j-1]);
        }
    }
}
}  // namespace tsume
