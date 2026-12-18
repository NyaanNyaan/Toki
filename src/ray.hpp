#pragma once

#include "board.hpp"

namespace tsume::search {

// If all evasions are drops, there is no ordinary resistance to
// compare the nearest square against. A free capture there must mate
// immediately. This test depends only on the board, not the hands.
inline bool first_block_only(const Board& checked, Move d) {
    return d.is_drop() && distance(checked.king[Defend],d.to())==1 &&
           !checked.has_evasion(false);
}

// Compare resistance along a single ray, without first computing its
// length. All comparisons in this file require unrestricted tsume rules.
//
// D(x) is the position with the checking slider on x. B(x) counts just
// ordinary king flights. We prove for each possible block on y that the
// unpromoted (or already promoted) checker can take it for free, reaching
// D(y), and D(y) <= B(x). Then every drop at x is futile, D(x) = B(x).
// Apply the same argument at y first. Each free take shortens the ray.
//
// Tests supplies a node charge, a sufficient test for the minimum possible
// attacking score, and an unconditional disproof for one unmatched check.
template<class Tests>
class RayComparison {
    Tests& tests;

    // The two boards differ only in the location of this one man.
    // Every check from the far board must have a no-worse counterpart
    // on the near board, unless it has been refuted outright.
    bool checks(const Board& far, int x, const Board& near, int y, int depth) {
        MoveList left, right;
        far.generate(Attack,left);
        near.generate(Attack,right);
        for (Move m : left) {
            tests.visit();
            if (m.from()==x) {
                auto same = right.find(Move(y,m.to(),0,0,m.promotes()).code);
                if (same && same.after()==m.after() && same.capture==m.capture) continue;
            }
            Board child = far;
            child.play(Attack,m);
            if (depth && m.from()==x && !m.capture && child.checkers(Defend)==bit(m.to()) &&
                closer(child,m,near,y,right,depth-1)) continue;
            if (!tests.refuted(child)) return false;
        }
        return true;
    }

    // A second placement of the same checker can itself be closer to
    // the king. Only D(near) needs its drops eliminated here. On the
    // far side ordinary replies alone already give a lower bound.
    bool closer(const Board& far, Move check, const Board& before, int y,
                const MoveList& candidates, int depth) {
        Bits between = table::between[far.king[Defend]][check.to()];
        for (Move m : candidates) {
            if (m.from()!=y || m.capture || !(between & bit(m.to())) ||
                m.after()!=check.after()) continue;
            Board near = before;
            near.play(Attack,m);
            if (near.checkers(Defend)!=bit(m.to())) continue;
            Bits done = 0;
            if (ordinary(far,check.to(),near,m.to(),depth) && reduce(near,m.to(),depth,done))
                return true;
        }
        return false;
    }

    // Prove B(x) >= B(y). Moving the checker may remove a flight or
    // allow another one. Compare every legal flight on the near board.
    bool ordinary(const Board& far, int x, const Board& near, int y, int depth) {
        MoveList outer, inner;
        far.generate(Defend,outer);
        near.generate(Defend,inner);
        bool flight = false;
        for (Move m : outer) {
            if (m.is_drop()) continue;
            if (m.before!=King || m.capture) return false;
            flight = true;
        }
        for (Move m : inner) {
            if (m.is_drop()) continue;
            if (!flight || m.before!=King || m.capture) return false;
            Board b = near;
            b.play(Defend,m);
            if (tests.minimum(b)) continue;
            if (!outer.find(m.code)) return false;
            Board a = far;
            a.play(Defend,m);
            if (!checks(a,x,b,y,depth)) return false;
        }
        return true;
    }

    bool reduce(const Board& b, int x, int depth, Bits& done) {
        if (done & bit(x)) return true;
        tests.visit();
        MoveList replies;
        b.generate(Defend,replies);
        Bits ray = table::between[b.king[Defend]][x];
        Bits seen = 0;
        for (Move drop : replies) {
            if (!drop.is_drop()) {
                if (drop.before!=King || drop.capture) return false;
                continue;
            }
            int y = drop.to();
            if (seen & bit(y)) continue;
            if (!(ray & bit(y))) return false;
            seen |= bit(y);
            Board near = b;
            near.play(Defend,drop);
            MoveList takes;
            near.generate(Attack,takes);
            Move take = takes.find(Move(x,y,0,0).code);
            if (!take) return false;
            near.play(Attack,take);
            near.give_back(drop.before);
            if (near.checkers(Defend)!=bit(y) || !ordinary(b,x,near,y,depth) ||
                !reduce(near,y,depth,done)) return false;
        }
        // Free takes by the same man leave identical hands and board
        // at a given square, independently of intermediate drops.
        done |= bit(x);
        return true;
    }

public:
    explicit RayComparison(Tests& probes) : tests(probes) {}
    bool all_futile(const Board& b) {
        Bits check = b.checkers(Defend);
        if (!check || many(check)) return false;
        Bits done = 0;
        return reduce(b,first(check),2,done);
    }
};

}  // namespace tsume::search
