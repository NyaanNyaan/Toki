#pragma once

#include "engine.hpp"

namespace tsume::search {

// Look for a *cooperative* circuit through a given legal check. The
// caller must establish resistance against all other checks along the
// way, as well as against any zero-cost captures of the proposed blocks.
template<class Test>
bool king_return(const Board& start, Move check, Test&& test) {
    bool quiet = !check.is_drop() && !check.capture && !check.promotes();
    int king = start.king[Defend];
    if (!quiet && ((check.capture!=Rook && check.capture!=Bishop) ||
                   raw(check.before)!=check.capture || distance(king,check.to())!=1))
        return false;
    std::array<Board,9> boards;
    std::array<Move,8> path;
    boards[0] = start;
    auto append = [&](int i, Move m) {
        path[i] = m;
        boards[i+1] = boards[i];
        boards[i+1].play(i&1 ? Defend : Attack,m);
    };
    auto legal = [&](int i, Move request) {
        MoveList moves;
        boards[i].generate(i&1 ? Defend : Attack,moves);
        Move actual = moves.find(request.code);
        if (!actual) return false;
        append(i,actual);
        return true;
    };
    auto visit = [&](int n) {
        return same_position(start,boards[n]) &&
               test(std::span(boards).first(n),std::span<const Move>(path).first(n));
    };
    append(0,check);
    if (quiet) {
        MoveList replies;
        boards[1].generate(Defend,replies);
        for (Move d : replies) {
            if (d.before!=King || d.capture) continue;
            append(1,d);
            if (legal(2,Move(check.to(),check.from(),check.before,0)) &&
                legal(3,Move(d.to(),king,King,0)) && visit(4)) return true;
        }
        return false;
    }

    // The checking major captures its counterpart and is taken by
    // the king. Drop the captured major, exchange two identical men
    // on the vacated squares, and rebuild the original checking ray.
    if (!legal(1,Move(king,check.to(),King,0))) return false;
    MoveList checks;
    boards[2].generate(Attack,checks);
    for (Move a : checks) {
        if (!a.is_drop() || a.before!=check.capture) continue;
        append(2,a);
        MoveList replies;
        boards[3].generate(Defend,replies);
        for (Move d : replies) {
            if (!d.is_drop() || d.to()!=check.from()) continue;
            append(3,d);
            if (legal(4,Move::drop(d.before,king)) &&
                legal(5,Move(check.to(),king,King,0)) &&
                legal(6,Move(a.to(),check.from(),a.before,0,a.before!=check.before)) &&
                legal(7,Move::drop(check.capture,check.to())) && visit(8)) return true;
        }
    }
    return false;
}

// A different sacrifice on the same square can restore both players'
// earlier reserves. Use the recorded moves *only* to propose a circuit.
// No earlier position has a verified lower bound yet.
template<class Test>
bool drop_return(const Board& start, Move check, std::span<const Move> line, int at,
                 const History& history, Test&& test) {
    if (at<2 || at+1>=int(line.size()) || !check.is_drop() || !line[at].is_drop() ||
        check.to()!=line[at].to() || line[at+1].before!=King || !line[at+1].capture)
        return false;
    std::vector<Board> positions;
    std::vector<Move> moves;
    Board b = start;
    auto append = [&](Move request) {
        Side side = moves.size()&1 ? Defend : Attack;
        MoveList legal;
        b.generate(side,legal);
        Move m = legal.find(request.code);
        if (!m || (side==Defend && !m.is_drop() && b.lone_interposition(m))) return false;
        positions.push_back(b);
        moves.push_back(m);
        b.play(side,m);
        return !history.banned(position_key(b.key,other(side)),b.hand[Attack]);
    };
    for (int i=0; i<8 && at+i<int(line.size()); ++i) {
        if (!append(i ? line[at+i] : check)) return false;
        if (!(i&1)) continue;
        int prior = history.find(position_key(b.key,Attack),b.hand[Attack],at-1);
        if (prior<0 || (prior&1) || prior+48<at || at-prior+i+2>=int(line.size())-at) continue;
        for (int j=prior; j<at; ++j)
            if (!append(line[j])) return false;
        return same_position(b,start) && test(std::span(positions),std::span<const Move>(moves));
    }
    return false;
}

// A sacrificial check may also be legal with the opposite promotion
// choice. Only the actual king capture and identical resulting position
// allow the resistance to be reused.
inline bool captured_into(Board child, Move take, const Board& after) {
    MoveList legal;
    child.generate(Defend,legal);
    Move d = legal.find(take.code);
    if (!d || d.before!=King || !d.capture) return false;
    child.play(Defend,d);
    return same_position(child,after);
}
}  // namespace tsume::search
