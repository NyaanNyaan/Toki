#include "engine.hpp"

namespace tsume {
using namespace search;

// An interposition may be made on either of two checking diagonals.
// The two king flights and the checking piece's two non-captures
// return to the same position, with a pawn transferred. Prove that
// these four moves are optimal in the virtual game without having to
// find the exact score at the end of the circuit. See line-bounds.md.
struct Solver::Impl::PawnReturn {
    Impl& e;
    explicit PawnReturn(Impl& engine) : e(engine) {}
    // X is the checked position, V the result of taking and returning
    // the pawn. V -> M -> C -> F -> X is the proposed optimal line.
    // From C, a second block and capture lead to R and the same flight
    // from R leads to Q. Q can check to reach V. Store R and Q with
    // the original hands, not the hands after a real capture.
    Board X, V, M, C, F, R, Q;
    Move drop, take, out, check, back, restore, second;
    std::span<const Move> line;

    static bool follow(Board& b, Side turn, Move hint) {
        MoveList moves;
        b.generate(turn,moves);
        Move m = moves.find(hint.code);
        if (!m) return false;
        b.play(turn,m);
        return true;
    }

    bool prepare(const Board& root, const PawnCircuit& lap, std::span<const Move> moves) {
        line = moves;
        X = root;
        drop = lap.drop;
        take = lap.guide[0];
        out = lap.guide[1];
        check = lap.guide[2];
        back = lap.guide[3];
        restore = lap.guide[4];
        if (distance(root.king[Defend],drop.to())<2 || out.capture || back.capture ||
            check.capture || restore.capture || out.before!=King || back.before!=King) return false;
        V = X;
        V.play(Defend,drop);
        MoveList checks;
        V.generate(Attack,checks);
        for (Move m : checks) if (m.to()==drop.to() && m!=take) return false;
        V.play(Attack,take);
        V.give_back(Pawn);
        if (!(V.checkers(Defend)&bit(take.to()))) return false;
        M = V;
        M.play(Defend,out);
        C = M;
        C.play(Attack,check);
        F = C;
        F.play(Defend,back);

        MoveList replies;
        C.generate(Defend,replies);
        for (Move d : replies) {
            if (!d.is_drop() || d.before!=Pawn) continue;
            R = C;
            R.play(Defend,d);
            if (!follow(R,Attack,Move(check.to(),d.to(),check.after(),Pawn))) continue;
            R.give_back(Pawn);
            Q = R;
            if (!follow(Q,Defend,back)) continue;
            Board end = Q;
            if (follow(end,Attack,Move(d.to(),take.to(),check.after(),0)) &&
                same_position(end,V)) {
                second = d;
                return true;
            }
        }
        return false;
    }

    // A conditional failure may only refer to the two attacks M,Q
    // with the same or fewer pawns. All other hands must be refuted.
    // The auxiliary search never runs with actual minimax scores.
    bool closes() {
        e.fresh_scores(X);
        e.history.avoid_prefix();
        e.history.add(0,position_key(M.key,Attack),M.hand[Attack]);
        e.history.add(1,position_key(Q.key,Attack),Q.hand[Attack]);
        LineProof group{MaxPly-1,MaxPly-1,MaxPly-1,0};
        e.joint = &group;
        struct Clear {
            Impl& e;
            ~Clear() { e.joint = nullptr; }
        } clear{e};
        auto escape = [&](Board b, Side turn, int effort) {
            if (turn==Attack && e.history.covering(position_key(b.key,turn),b.hand[Attack],1)>=0)
                return true;
            return e.escape_probe(b,turn,effort).nomate();
        };
        auto others = [&](const Board& pos, Move skip) {
            MoveList checks;
            pos.generate(Attack,checks);
            for (Move x : checks) {
                if (x==skip) continue;
                Board q = pos;
                q.play(Attack,x);
                if (escape(q,Defend,2'700'000)) continue;
                MoveList moves;
                q.generate(Defend,moves);
                if (std::none_of(moves.begin(),moves.end(),[&](Move d) {
                    Board r = q;
                    r.play(Defend,d);
                    return escape(r,Attack,24'700'000);
                })) return false;
            }
            return true;
        };
        Board after = X;
        after.play(Defend,drop);
        return others(M,check) && others(Q,{}) && others(F,restore) && others(after,take);
    }

    // X has a physical mate if every reply except the drop does, and
    // the side lines up to the next X are covered. Induct on the number
    // of pawns still in the defending hand. Only a physical mate is
    // transferred to a stronger hand, never a bound on its score.
    bool off_path() {
        auto short_replies = [&](const Board& b, Move main, Move other, int plies) {
            MoveList moves;
            b.generate(Defend,moves);
            for (Move d : moves) {
                if (d==main || d==other) continue;
                Board q = b;
                q.play(Defend,d);
                e.fresh_scores(q);
                if (!e.root_window(q,Attack,score(plies-1))) return false;
            }
            return true;
        };
        // A real second block gives one more pawn to the attacker.
        Board actual = R;
        actual.reclaim(Pawn);
        if (!short_replies(V,out,{},38) || !short_replies(C,back,second,36) ||
            !short_replies(actual,back,{},34)) return false;
        MoveList moves;
        X.generate(Defend,moves);
        for (Move d : moves) {
            if (d==drop) continue;
            Board q = X;
            q.play(Defend,d);
            e.fresh_scores(q);
            if (d==out) {
                e.seed_line(q,Attack,line.subspan(1),Hint::Supplied);
                if (!e.search_root(q,Attack).mate()) return false;
            } else if (!e.can(q,Attack,score(53),0)) return false;
        }
        return true;
    }

    // The unblocked flight at X must resist for 34 plies or more.
    // Prove a common lower bound on the first 33 plies after it.
    bool resists() {
        Board q = X;
        q.play(Defend,out);
        e.fresh_scores(q);
        e.long_line = true;
        e.supplied_length = int(line.size())-1;
        auto tail = line.subspan(1);
        constexpr int last = 32;
        for (int i=0; i<=last; ++i) {
            Side turn = Side(i&1);
            e.history.add(i,position_key(q.key,turn),q.hand[Attack]);
            if (i<last) q.play(turn,tail[i]);
        }
        return e.prove_line_bounds(q,last,tail,3,true)==0;
    }

    // Every non-exit check either fails outright or leads back to M
    // or Q. The only exit from there spends three paid plies before
    // reaching X: two non-capturing checks with a king flight between
    // them. At a weaker X the defender can drop the pawn again. This
    // returns to M (even a free capture cannot escape the set).
    // Thus V >= X+4 plies. In particular the drop at X cannot be
    // discounted. All other checks after it being covered, X pays for
    // the real pair plus V with one extra pawn. The competing block
    // at C reaches that same V in four plies, at most X+2. The other
    // defences have absolute upper bounds, hence V = X+4.
    bool prove() {
        return closes() && off_path() && resists();
    }
};

void Solver::Impl::prepare_pawn_returns(Board b, std::span<const Move> line, Verification& report) {
    if (history.restricted() || history.watch || replaying || joint ||
        rules==Rules::Legal || line.size()<39 || table.maximum*sizeof(Bucket)>(512u<<20)) return;
    // Start with the last candidates. A longer tail makes the physical
    // side proof more expensive, but it need not lengthen the interval
    // used for the relative comparison. Freeze every exemption before
    // the first scored position, including those far from the end.
    const int last = int(line.size())-38;
    for (int i=0; i<last; ++i) b.play(Side(i&1),line[i]);
    for (int at=last; at>0; --at) {
        if (at!=last) b.undo(Side(at&1),line[at]);
        if (!(at&1) || line[at-1].capture!=Pawn ||
            nonpawn_count(b.hand[Attack]) || number(b.hand[Attack],Pawn)<2) continue;
        auto tail = line.subspan(at);
        auto lap = pawn_circuit(b,tail);
        if (!lap.drop || std::any_of(retraced.begin(),retraced.end(),[&](const Retraced& r) {
            return same_position(b,r.pos) && (r.squares&bit(lap.drop.to()));
        })) continue;
        const bool distant = tail.size()>96;
        auto trial = std::make_unique<Impl>(int(std::min<std::size_t>(
            distant ? 16 : 32,table.maximum*sizeof(Bucket)>>20)));
        PawnReturn proof{*trial};
        if (!proof.prepare(b,lap,tail)) continue;
        trial->start(b,budget.limits,true,rules);
        budget.mark("retrace",at+1,line[at],lap.drop);
        TrialBudget charge(budget,trial->budget);
        bool valid = false;
        const int allowance = distant ? 520'000'000 : 260'000'000;
        if (!trial->try_nodes(allowance,[&] { valid = proof.prove(); }) || !valid) continue;
        if (add_retrace(b,lap.drop))
            report.retrace_loops.push_back({at+1,lap.drop,proof.take,proof.V,
                {proof.out,proof.check,proof.back,proof.restore},{}});
    }
}

} // namespace tsume
