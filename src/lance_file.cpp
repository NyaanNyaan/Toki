#include "engine.hpp"
#include <algorithm>

namespace tsume::search {
namespace {
using Line = std::vector<Move>;

// The king travels along a file. One direction trades lances, while
// the other gives up golds to advance a lance. At the ends, two horses
// can alternate checks by moving between adjacent diagonals.
struct LanceFile {
    Board b;
    Budget& budget;
    Line path;
    LanceFile(const Board& start, Budget& work) : b(start), budget(work) {}
    int axis = 0;
    int king() const { return b.king[Defend]; }
    int row() const { return rank(king()); }
    int at(int y) const { return unsigned(y)<9 ? square(axis,y) : None; }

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
};
}  // namespace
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
                scout(after,Attack,0,18'000'000,Inf);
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
                v = scout(q,turn,0,std::min(30'000,int(end-budget.stats.nodes)),Inf);
            if (!v.solved() && budget.stats.nodes<end)
                v = scout(q,turn,0,int(end-budget.stats.nodes),Inf);
            if (!v.mate() || !j) break;
            q.undo(other(turn),moves[j-1]);
        }
    }
}
}  // namespace tsume
