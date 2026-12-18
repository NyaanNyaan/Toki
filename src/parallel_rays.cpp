#include "route.hpp"

namespace tsume::search {
namespace {
using Line = std::vector<Move>;

// Two adjacent bishops (one promoted) command parallel diagonals. A
// friendly blocker can walk between the rays, opening alternate checks.
// For each step of that piece search for a return of the horse to its
// starting square. On the turns of the walk the rook and its blocker
// can change ranks while the horse makes a shorter excursion.
struct ParallelRays {
    Board board;
    Budget& budget;
    Line path;
    int front, rear, first_king, second_king, flight, start, step, shift;
    int rook, screen, far;
    int index = 0, direction = 1;

    ParallelRays(const Board& root, Budget& work) : board(root), budget(work) {}

    bool detect() {
        Bits bishops = board.pieces[Attack][Bishop], rooks = board.pieces[Attack][Rook];
        if (count(bishops)!=2 || !rooks || !number(board.hand[Attack],Pawn) ||
            !number(board.hand[Defend],Pawn)) return false;
        front = pop(bishops);
        rear = first(bishops);
        if (board.at(front)!=Horse) std::swap(front,rear);
        shift = rear-front;
        if (board.at(front)!=Horse || board.at(rear)!=Bishop || std::abs(shift)!=9)
            return false;
        first_king = board.king[Defend];
        second_king = first_king+shift;
        if (unsigned(second_king)>=81 || board.cell[second_king] ||
            (table::between[rear][second_king]&board.occupied)) return false;
        Bits blocker = table::between[front][first_king] & board.occupied;
        if (count(blocker)!=1 || !(blocker&board.pieces[Attack][Gold])) return false;
        start = first(blocker);
        step = (front-first_king)/distance(front,first_king);
        if (std::abs(step)!=10 && std::abs(step)!=8) return false;
        flight = first_king+step-shift;
        if (unsigned(flight)>=81 || distance(first_king,flight)!=1) return false;
        far = 2*distance(front,start)-1;
        if (far<3) return false;
        while (rooks) {
            rook = pop(rooks);
            if (rank(rook)!=rank(second_king)) continue;
            Bits cover = table::between[rook][second_king] & board.occupied;
            if (count(cover)!=1 || !(cover&board.side[Defend])) continue;
            screen = first(cover);
            return true;
        }
        return false;
    }

    // Even stations are on the horse's diagonal, odd ones on the
    // bishop's. The board at the goal differs only at the named squares.
    int point(int i) const { return start+i/2*step+(i&1)*shift; }

    bool advance(bool exchange) {
        bool outward = !(index&1);
        int next = index+direction;
        bool turn = next==far;
        int from = point(index), to = point(next);
        int king = outward ? second_king : first_king;
        if (board.cell[to] || board.king[Defend]==king) return false;
        Move block(from,to,board.at(from),0);
        Key goal = board.key_after(Attack,block) ^ board.key ^
                   board.key_after(Defend,Move(board.king[Defend],king,King,0));
        Hand reserve = board.hand[Attack];
        int dest = None, cover = None;
        if (exchange) {
            // Move onto the other rank. Once promoted, the dragon can
            // also take a step towards the king on every return trip.
            int dx = file(second_king)>file(rook) ? 1 : -1;
            dest = rook+(turn ? -shift : shift+dx);
            cover = screen+(turn ? -shift : shift);
            if (unsigned(dest)>=81 || unsigned(cover)>=81 || board.cell[dest] ||
                board.cell[cover] || board.attackers(dest,Defend)) return false;
            goal ^= board.key_after(Attack,Move(rook,dest,board.at(rook),0,board.at(rook)==Rook))
                  ^ board.key_after(Defend,Move(screen,cover,board.at(screen),0));
            if (turn) {
                if (!number(reserve,Pawn)) return false;
                reserve -= unit(Pawn);
            }
        }

        auto expand = [&](RouteStep state, auto push) {
            auto [q,side,depth,last,previous] = state;
            MoveList legal;
            q.generate(side,legal);
            for (Move m : legal) {
                if (!depth) {
                    if (m==block) push(m);
                } else if (!outward) {
                    if (m.before==King && m.to()==first_king) push(m);
                } else if (side==Defend) {
                    if (!turn && depth==1) {
                        if (m.before==Pawn && m.is_drop() && distance(m.to(),front)==1) push(m);
                    } else if (m.before==King) {
                        if (m.capture && raw(m.capture)!=Pawn) continue;
                        if (m.to()==first_king || m.to()==second_king || m.to()==flight) push(m);
                    } else if (exchange && m.from()==screen && m.to()==cover) push(m);
                } else if (m.before==Horse) {
                    if ((m.capture && m.capture!=Pawn) || distance(m.to(),m.from())>1) continue;
                    if (turn && q.hand[Attack]==board.hand[Attack]) continue;
                    if (!turn && depth==2 && !m.capture) continue;
                    if (!q.attackers(m.to(),Defend)) push(m);
                } else if (m.before==Pawn) {
                    // Replace the block with a checking pawn, and offer
                    // it to the king after the horse has returned.
                    if (m.is_drop()) {
                        if (q.king[Defend]!=second_king ||
                            q.cell[turn ? front : start]!=piece(Attack,Horse)) continue;
                    } else if (m.to()!=second_king || !m.promotes() ||
                               q.cell[front]!=piece(Attack,Horse)) continue;
                    push(m);
                } else if (exchange && m.from()==rook && m.to()==dest && m.after()==Dragon) {
                    if (q.king[Defend]!=(turn ? first_king : second_king)) continue;
                    if (!turn && q.cell[front]!=piece(Attack,Horse)) continue;
                    push(m);
                }
            }
        };
        auto plan = route(board,goal,reserve,4096,64,budget,expand);
        if (plan.empty() || path.size()+plan.size()>=MaxPly) return false;
        for (Move m : plan) {
            board.play(Side(path.size()&1),m);
            path.push_back(m);
        }
        if (exchange) {
            rook = dest;
            screen = cover;
        }
        if (next==far || (next==1 && direction<0)) direction = -direction;
        index = next;
        return true;
    }

    Line project(int& period) {
        if (!detect()) return {};
        int previous = 0, span = 0;
        for (int i=0; i<128; ++i) {
            int next = index+direction;
            bool returning = next==1 && direction<0;
            if (!advance(next==far || returning)) {
                // The next square of the rook's path might be guarded.
                // Still try completing the last trip of the horse.
                if (returning) advance(false);
                break;
            }
            if (index==far) {
                if (previous) span = (int(path.size())-previous)/2;
                previous = int(path.size());
            }
        }
        if (!span || path.size()<128) return {};
        period = span;
        return std::move(path);
    }
};
} // namespace

std::vector<Move> parallel_rays(const Board& root, int& period, Budget& budget) {
    return ParallelRays(root,budget).project(period);
}
} // namespace tsume::search
