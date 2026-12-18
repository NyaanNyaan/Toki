#include "engine.hpp"

namespace tsume {
using namespace search;

// Exception for a moving interposition on a square with no legal drop.
// Taking the man removes him from the board. Returning him to the
// defender's hand (as for a drop) would invent a new defensive resource.
// Keep two legal boards instead. Check that the original mating strategy
// still works and requires none of the extra material in the second hand.
bool Solver::Impl::board_block_futile(const Board& b, Move block, int upper, int ply, BlockTake* witness) {
    assert(rules!=Rules::Legal && b.lone_interposition(block));
    if (ply+2>=MaxPly) throw Stop{"depth"};
    Board after = b;
    after.play(Defend,block);
    budget.visit(ply+1,&after);
    if (history.banned(position_key(after.key,Attack),after.hand[Attack])) return false;
    int checker = first(b.checkers(Defend));
    auto& checks = frame(ply+1).moves();
    generate(after,Attack,checks);
    for (Move take : checks) {
        if (take.to()!=block.to() || (take.from()!=checker && rules!=Rules::Thematic)) continue;
        if (witness && !(witness->from & bit(take.from()))) continue;
        after.play(Attack,take);
        if (take.from()!=checker) {
            // In thematic play another piece can mate, but may not start
            // a new continuation. Even a discovered check is finite
            // here: each moving interposition removes a board piece.
            if (!history.banned(position_key(after.key,Defend),after.hand[Attack]) &&
                !after.has_evasion(false,false) && can(after,Defend,ending(after),ply+2)) {
                if (witness) witness->move = take;
                return true;
            }
        } else if (after.checkers(Defend) & bit(take.to())) {
            Board original = b;
            if (shared_mate(original,after,Defend,upper,ply+2,checker,take.to(),true)) {
                if (witness) witness->move = take;
                return true;
            }
        }
        after.undo(Attack,take);
    }
    return false;
}

// For each remaining defence there must be a corresponding defence on
// the original board. Each attack needs just one common optimal check.
// The checker can now start on the interposition square. Even if taking
// promoted it, require the same resulting piece on the same destination.
bool Solver::Impl::shared_mate(Board& a, Board& b, Side turn, int value, int ply,
                               int from, int relocated, bool first_pair) {
    budget.visit(ply,&b);
    if (history.banned(position_key(b.key,turn),b.hand[Attack])) return false;
    if (turn==Defend) {
        if (!b.has_evasion(false,false) && can(b,Defend,ending(b),ply)) return true;
        if (value<3) return false;
    }
    if (ply+1>=MaxPly) throw Stop{"depth"};
    auto& list = frame(ply).moves();
    window_moves(a,turn,list,ply);
    std::vector<Move> original(list.begin(),list.end());
    window_moves(b,turn,list,ply);
    if (turn==Defend) {
        // At the first comparison only unconditional replies have been
        // scored. Never justify ignoring two blocks by each other.
        for (Move y : list) {
            auto match = std::find(original.begin(),original.end(),y);
            if (match==original.end() || match->before!=y.before || match->capture!=y.capture)
                return false;
            Move x = *match;
            if (first_pair && (x.is_drop() || a.lone_interposition(x))) return false;
            a.play(Defend,x);
            b.play(Defend,y);
            bool ok = can(a,Attack,value-2,ply+1);
            if (ok) {
                int best = optimal(a,Attack,value-2,ply+1);
                ok = shared_mate(a,b,Attack,best,ply+1,from,relocated);
            }
            b.undo(Defend,y);
            a.undo(Defend,x);
            if (!ok) return false;
        }
        return true;
    }
    const auto preferred = hint(a,Attack);
    if (preferred) {
        auto it = std::find_if(original.begin(),original.end(),[&](Move m){ return m.code==preferred; });
        if (it!=original.end()) std::iter_swap(original.begin(),it);
    }
    for (Move x : original) {
        bool moved = x.from()==from;
        for (Move y : list) {
            if (y.from()!=(moved ? relocated : x.from()) || y.to()!=x.to() ||
                y.after()!=x.after() || y.capture!=x.capture) continue;
            a.play(Attack,x);
            b.play(Attack,y);
            bool ok = can(a,Defend,value-2,ply+1) &&
                      shared_mate(a,b,Defend,value-2,ply+1,moved ? -1 : from,relocated);
            b.undo(Attack,y);
            a.undo(Attack,x);
            if (ok) return true;
        }
    }
    return false;
}

}  // namespace tsume
