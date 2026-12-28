#pragma once

#include "engine.hpp"
#include <unordered_set>

namespace tsume::search {

// If two identical pieces can capture the same man, the remaining
// piece may later reach the same square from either starting point.
// Regenerate every intervening move, including its captured piece.
// The supplied moves and the alternative must be legal at their roots.
// Return a cooperative path through the first such exchange, not a proof.
template<class Visit>
std::vector<Move> exchange_route(Board b, Side turn, Move alternative,
                                 std::span<const Move> line, Visit&& visit) {
    if (line.size()<3) return {};
    const Move chosen = line.front();
    if (!chosen.capture || alternative.to()!=chosen.to() ||
        alternative.before!=chosen.before || alternative.after()!=chosen.after() ||
        alternative.from()==chosen.from()) return {};
    Board original = b;
    const Side mover = turn;
    original.play(turn,chosen);
    b.play(turn,alternative);
    turn = other(turn);
    if (!visit(b,turn)) return {};
    std::vector<Move> path{alternative};
    MoveList legal;
    for (Move m : line.subspan(1)) {
        original.play(turn,m);
        bool replace = turn==mover && m.from()==alternative.from();
        if (replace) m = Move(chosen.from(),m.to(),m.before,m.capture,m.promotes());
        b.generate(turn,legal);
        Move actual = legal.find(m.code);
        if (!actual) return {};
        path.push_back(actual);
        b.play(turn,actual);
        turn = other(turn);
        if (!visit(b,turn)) return {};
        if (replace) {
            if (!same_position(b,original)) return {};
            return path;
        }
    }
    return {};
}

}  // namespace tsume::search
