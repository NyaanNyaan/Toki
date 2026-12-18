#include "route.hpp"

namespace tsume::search {
namespace {

using Line = std::vector<Move>;
using View = std::span<const Move>;

// The king moves around three sides of a small square. The near horse
// goes out and back while a rook promotes, captures the blocking rook
// and is recaptured. The same exchange may allow checks by a second
// horse at quite different distances from the king.
bool exchange(View f) {
    return f[0].before==Horse && f[1].before==King &&
           f[2].before==Rook && f[2].promotes() &&
           f[3].is_drop() && f[3].before==Rook &&
           f[4].before==Horse && f[4].from()==f[0].to() && f[4].to()==f[0].from() &&
           f[5].before==King && f[6].from()==f[2].to() && f[6].capture==Rook &&
           f[7].before==King && f[7].capture==Dragon;
}

// Use only legal moves, both when inferring a route between endpoints
// and when repeating a previously observed check. No part of this
// cooperative path is counted as evidence that a position is won.
struct Return {
    Board b;
    Budget& budget;
    View finish;
    Line path;
    int home, below, above, side, dx;
    int remote = None, previous = None, gate = None;

    Return(const Board& root, Budget& work, View f)
        : b(root), budget(work), finish(f), home(f[7].to()), below(f[7].from()),
          above(f[1].from()), side(f[1].to()), dx(file(home)-file(below)) {}

    static int step(int from, int x, int y) {
        int u = file(from)+x, v = rank(from)+y;
        return unsigned(u)<9 && unsigned(v)<9 ? square(u,v) : None;
    }

    bool play(Move candidate) {
        if (path.size()+1>=MaxPly) return false;
        budget.visit(0);
        Side turn = Side(path.size()&1);
        MoveList moves;
        b.generate(turn,moves);
        Move m = moves.find(candidate.code);
        if (!m) return false;
        b.play(turn,m);
        path.push_back(m);
        return true;
    }

    bool follow(View moves) {
        if (moves.empty()) return false;
        for (Move m : moves) if (!play(m)) return false;
        return true;
    }

    // Find a short way to spend a pawn, draw the king back up the
    // file and install the rook. A check from the other horse may
    // have to be inserted in the middle of that sequence.
    bool prepare(Move horse = {}, Move block = {}, bool early = false) {
        if (!number(b.hand[Attack],Pawn) || !number(b.hand[Attack],Rook)) return false;
        int slot = finish[2].from();
        Key key = b.key_after(Defend,Move(home,above,King,0)) ^
                  table::zobrist[piece(Attack,Rook)][slot];
        Hand reserve = b.hand[Attack]-unit(Rook)-unit(Pawn);
        if (horse) {
            key ^= b.key_after(Attack,horse) ^ b.key_after(Defend,block);
            if (horse.capture) reserve += unit(raw(horse.capture));
        }
        auto expand = [&](RouteStep s, auto push) {
            auto [q,turn,depth,last,prev] = s;
            MoveList moves;
            q.generate(turn,moves);
            if (early && turn==Attack && distance(q.king[Defend],home)==1) {
                if (Move m = moves.find(horse.code)) push(m);
            }
            for (Move m : moves) {
                if (turn==Attack) {
                    if (m==horse) {
                        if (!m.capture || number(q.hand[Attack],Pawn)<number(b.hand[Attack],Pawn))
                            push(m);
                    } else if (m.before==Rook && !m.promotes() && !m.capture &&
                               (m.is_drop() ? distance(home,m.to())<=1 : m.to()==slot)) push(m);
                    else if (m.before==Pawn && distance(m.to(),home)<=1 && !m.capture) push(m);
                } else if (horse && last==horse) {
                    if (m==block) push(m);
                } else if (m.before==King && distance(home,m.to())<=1 &&
                           (!m.capture || raw(m.capture)==Pawn)) push(m);
            }
        };
        if (!follow(route(b,key,reserve,6000,16,budget,expand))) return false;
        if (horse) remote = horse.to();
        return true;
    }

    bool landing(int to, int king, bool capture = false) const {
        if (to==None || king==None || !table::between[king][to]) return false;
        auto p = b.cell[to];
        return (!p && !capture) || p==piece(Defend,Tokin) || p==piece(Defend,Pawn);
    }

    // Consider all tokin interpositions, favouring a guard already
    // seen moving back and forth on the file.
    bool shift(int to, int king, bool setup, bool early = false) {
        if (!landing(to,king)) return false;
        Move horse(remote,to,Horse,b.at(to));
        Line blocks;
        Bits guards = b.pieces[Defend][Gold];
        while (guards) {
            int from = pop(guards);
            if (b.at(from)!=Tokin) continue;
            Bits mask = table::step[piece(Defend,Tokin)][from] &
                        table::between[king][to] & ~b.occupied;
            while (mask) blocks.emplace_back(from,pop(mask),Tokin,0);
        }
        auto merit = [&](Move m) {
            int same = file(m.from())==file(m.to());
            return (previous==m.from() && same ? 30 : 0) +
                   (setup && horse.capture ? 1 : 4)*same + rank(m.to())-rank(m.from());
        };
        std::stable_sort(blocks.begin(),blocks.end(),[&](Move a, Move d) { return merit(a)>merit(d); });
        for (Move block : blocks) {
            if (setup) {
                if (!prepare(horse,block,early)) continue;
            } else {
                Board save = b;
                auto n = path.size();
                if (!play(horse) || !play(block)) {
                    b = save;
                    path.resize(n);
                    continue;
                }
                remote = to;
            }
            previous = block.to();
            return true;
        }
        return false;
    }

    bool move_remote(int to) {
        if (to==None || !play(Move(remote,to,Horse,b.at(to)))) return false;
        remote = to;
        return true;
    }

    // First approach the next diagonal by capturing material, then
    // walk down the two adjacent diagonals until a pawn can block.
    bool approach() {
        int visit = step(home,dx,-1);
        bool entered = false;
        for (int to : {step(remote,0,1),step(remote,-dx,0),step(remote,dx,0),step(remote,0,-1)}) {
            if (!landing(to,visit,true) || !shift(to,visit,true)) continue;
            entered = true;
            break;
        }
        if (!entered || !follow(finish) || !shift(step(remote,-dx,1),home,false)) return false;
        for (int n=0; n<9; ++n) {
            int to = step(remote,-dx,1);
            if (landing(to,below,true)) {
                if (!prepare() || !follow(finish.first(6)) || !move_remote(to)) return false;
                MoveList replies;
                b.generate(Defend,replies);
                for (Move m : replies) if (m.interposes() && m.before==Pawn) {
                    gate = m.to();
                    return play(m) && follow(finish.last(2));
                }
                return false;
            }
            if (!shift(step(remote,0,-1),above,true,n==0) || !follow(finish) ||
                !shift(step(remote,-dx,0),home,false)) return false;
        }
        return false;
    }

    // Replenish the two spent pawns with the near horse. The king
    // and all pieces except the two blocking pawns must be restored.
    bool collect(int adjacent) {
        if (b.cell[gate]!=piece(Defend,Pawn) || b.cell[adjacent]!=piece(Defend,Pawn)) return false;
        const auto& pawns = table::zobrist[piece(Defend,Pawn)];
        Key key = b.key ^ pawns[gate] ^ pawns[adjacent];
        auto expand = [&](RouteStep s, auto push) {
            MoveList moves;
            s.board.generate(s.turn,moves);
            for (Move m : moves) {
                if (s.turn==Attack) {
                    if (m.before==Horse && m.from()!=remote && distance(m.from(),m.to())==1 &&
                        (!m.capture || m.capture==Pawn)) push(m);
                } else if (m.before==King && !m.capture && (m.to()==below || m.to()==side)) push(m);
            }
        };
        return follow(route(b,key,b.hand[Attack]+2*unit(Pawn),1500,36,budget,expand));
    }

    bool trip(bool outward) {
        int adjacent = step(gate,dx,0);
        if (adjacent==None || !prepare() || !follow(finish.first(2))) return false;
        if (!move_remote(outward ? step(remote,dx,0) : step(remote,0,-1)) ||
            !play(Move::drop(Pawn,adjacent))) return false;
        if (!play(finish[4]) || !play(Move(side,above,King,0)) ||
            !shift(step(remote,dx,-1),above,false) || !follow(finish)) return false;
        if (step(remote,dx,0)==None) outward = false;
        if (!shift(outward ? step(remote,0,1) : step(remote,-dx,0),home,false)) return false;
        if (!prepare() || !follow(finish.first(6)) || !collect(adjacent)) return false;
        return move_remote(step(remote,-dx,1)) && play(Move::drop(Pawn,gate)) &&
               follow(finish.last(2));
    }

    Line project(View prefix, int& period) {
        if (std::abs(dx)!=1 || below!=step(home,-dx,1) || above!=step(home,0,-1) ||
            side!=step(home,-dx,0) || finish[2].from()!=step(home,dx,1)) return {};
        if (!follow(prefix)) return {};
        Bits horses = b.pieces[Attack][Bishop] & b.pieces[Attack][King];
        if (!many(horses) || !(horses&bit(finish[0].from()))) return {};
        remote = first(horses & ~bit(finish[0].from()));
        if (!approach()) return {};
        const int start = remote;
        bool outward = true;
        for (int n=0; n<18; ++n) {
            int before = remote, last = int(path.size());
            if (!trip(outward)) return {};
            if (remote==before) outward = false;
            if (remote==start) {
                if (n<2 || outward) return {};
                period = (int(path.size())-last)/2;
                return std::move(path);
            }
        }
        return {};
    }
};
}  // namespace

std::vector<Move> rook_return(const Board& root, View path, int& period,
                              std::vector<Key>& tried, Budget& budget) {
    for (int i=2; i+8<=int(path.size()) && tried.size()<12; i+=2) {
        View last = path.subspan(i,8);
        if (!exchange(last)) continue;
        View prefix = path.first(i+8);
        int pawns = 0;
        Key hash = 0;
        for (Move m : prefix) {
            hash = hash*0xf1debcea2eef369bULL + m.code;
            pawns += m.capture==Pawn;
        }
        if (pawns<2 || std::find(tried.begin(),tried.end(),hash)!=tried.end()) continue;
        tried.push_back(hash);
        auto line = Return(root,budget,last).project(prefix,period);
        if (!line.empty()) return line;
    }
    return {};
}
}  // namespace tsume::search
