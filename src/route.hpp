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

// A proposed material exchange can be much easier to describe by its
// endpoints than by the moves in between. Enumerate cooperative paths
// between attacking turns, letting the caller choose which legal moves
// to try. Pruning, duplicate detection and capacity limits affect only
// the candidate. No path here counts as proof of a mate or an escape.
struct RouteStep {
    const Board& board;
    Side turn;
    int depth;
    Move last;
    Move before_last;
};

template<class Expand>
std::vector<Move> route(const Board& start, Key goal, Hand reserve, int limit, int max_depth,
                        Budget& budget, Expand&& expand) {
    struct Node {
        Board board;
        Move move;
        int parent, depth;
    };
    std::vector<Node> tree;
    // Keep references to the node being expanded valid during push().
    tree.reserve(limit);
    std::unordered_set<Key> seen;
    auto push = [&](const Board& b, Move move, int from, int depth) {
        Key k = position_key(b.key,Side(depth&1)) ^ (b.hand[Attack]*0x9e3779b185ebca87ULL);
        if (int(tree.size())<limit && seen.insert(k).second)
            tree.push_back({b,move,from,depth});
    };
    push(start,{},-1,0);
    for (int i=0; i<int(tree.size()); ++i) {
        budget.visit(0);
        const auto& [b,move,parent,depth] = tree[i];
        Side turn = Side(depth&1);
        if (turn==Attack && b.key==goal && b.hand[Attack]==reserve) {
            std::vector<Move> line;
            for (int n=i; n; n=tree[n].parent) line.push_back(tree[n].move);
            std::reverse(line.begin(),line.end());
            return line;
        }
        if (depth>=max_depth) continue;
        Move prev = parent<0 ? Move{} : tree[parent].move;
        expand(RouteStep{b,turn,depth,move,prev},[&](Move m) {
            Board next = b;
            next.play(turn,m);
            push(next,m,i,depth+1);
        });
    }
    return {};
}

template<class Expand>
std::vector<Move> route(const Board& start, const Board& goal, int limit, int max_depth,
                        Budget& budget, Expand&& expand) {
    return route(start,goal.key,goal.hand[Attack],limit,max_depth,budget,std::forward<Expand>(expand));
}
}  // namespace tsume::search
