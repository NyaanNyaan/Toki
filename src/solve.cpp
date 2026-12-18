#include "engine.hpp"

namespace tsume {
using namespace search;

namespace {
// A probe may start inside a variation or use a reflected board. Only
// emit moves we can replay from the GUI position in its coordinates.
std::vector<Move> current_path(Board b, Side turn, std::span<const Move> path, bool reflect) {
    std::vector<Move> line;
    MoveList legal;
    for (Move next : path) {
        if (!next) break;
        b.generate(turn,legal);
        auto m = legal.find(reflect ? next.mirrored().code : next.code);
        if (!m || m.before!=next.before || m.capture!=next.capture) break;
        line.push_back(m);
        b.play(turn,m);
        turn = other(turn);
    }
    return line;
}
}  // namespace

Analysis Solver::run(const Board& pos, Side first, std::span<const Board> prefix,
                     const Options& opt, Limits limits, const Reporter& report) {
    pos.validate(first);
    Analysis result;
    auto& e = *impl_;
    const bool analyze = opt.optimal || opt.complete;
    const int limit = opt.complete ? MaxPly-1 : opt.limit;
    e.start(pos,limits,analyze,opt.thematic ? Rules::Thematic : Rules::Tsume);
    e.patterns.merges.phase = KingMerges::Sampling;
    if (!prefix.empty()) {
        auto prior = std::make_shared<History>();
        prior->load(prefix,first);
        e.history.prior = std::move(prior);
        if (e.history.earlier(position_key(pos.key,first),pos.hand[Attack])>=0) {
            result.status = Status::NoMate;
            if (opt.complete) result.check.verdict = Verdict::Incomplete;
            result.check.findings.push_back({Finding::Repetition,0,{},-1,{}});
            return result;
        }
    }
    Phase phase = Phase::Solving;
    Budget::Observer callback = [&](const Stats& stats, const Progress& p) {
        if (phase!=Phase::Solving) {
            report(phase,stats,p,result.line.pv,result);
            return;
        }
        auto path = std::span(e.patterns.path,std::min(p.depth,64));
        auto line = current_path(pos,first,path,false);
        if (line.empty()) line = current_path(pos,first,path,true);
        report(phase,stats,p,line,result);
    };
    if (report) e.budget.observer = &callback;
    e.budget.progress = {};
    e.budget.interval = e.budget.next_report = 1u<<20;
    struct Detach {
        Impl& e;
        ~Detach() { e.budget.observer = nullptr; e.checking_retraces = false; }
    } detach{e};
    auto change = [&](Phase next) {
        phase = next;
        e.budget.progress = {};
        // Show the first proof immediately. Later phase changes can resend
        // the same line many times, so leave those to the periodic updates.
        if (report && phase==Phase::Optimizing)
            report(phase,e.budget.snapshot(),{},result.line.pv,result);
    };
    try {
        e.budget.visit(0,&pos);
        Board b = pos;
        e.archive.enabled = true;
        std::optional<Value> opening;
        if (first==Attack && prefix.empty() && count(b.occupied)<24 &&
            nonpawn_count(b.hand[Attack])>=4)
            opening = e.opening(b);
        auto proof = opening ? *opening : e.initial_proof(b,first);
        if (proof.nomate()) {
            if (first==Defend) {
                MoveList replies;
                b.generate(Defend,replies);
                result.escape = replies.find(proof.best);
                if (!result.escape) throw Stop{"inconsistent escape"};
            }
            result.status = Status::NoMate;
            if (opt.complete) result.check.verdict = Verdict::Incomplete;
        } else {
            if (!proof.mate()) throw Stop{"no decision"};
            std::vector<int> upper;
            Result raw;
            const bool refining = analyze && (limit==MaxPly-1 || proof.len<=limit);
            // Use the backward pass where a rival check can trigger
            // an escape probe, below the long-window regime of root_window.
            const bool prepare = analyze && !refining && !e.history.restricted() &&
                                 !e.short_chase(score(limit-1)) && limit<48;
            const bool guide = !refining || proof.len>=64;
            Impl::Cursor cursor;
            e.recover(b,first,proof,raw,guide ? ProofLine::Guide : ProofLine::Longest,
                      (refining || prepare) ? &upper : nullptr,analyze && !refining ? &cursor : nullptr);
            e.patterns.merges.phase = KingMerges::Off;
            result.line = std::move(raw);
            result.status = Status::Mate;
            if (analyze) {
                change(Phase::Optimizing);
                if (refining) {
                    if (opt.historical && result.line.length>=96) {
                        cursor.physical = result.line;
                        cursor.upper = upper;
                    }
                    std::vector<Move> verified;
                    int score = e.refine_path(pos,first,result.line,std::move(upper),
                                              -2,Impl::RefinementLevels,&verified);
                    Result best;
                    e.exact_line(pos,first,score,best,verified);
                    result.line = std::move(best);
                    result.exact = true;
                } else e.limited_line(pos,first,limit,cursor,result,std::move(upper));
                if (opt.historical) {
                    change(Phase::Historical);
                    e.historical(pos,first,limit,cursor,result);
                }
                cursor = {};
                if (opt.complete) {
                    const auto prior = e.history.prior;
                    for (;;) {
                        change(Phase::Verifying);
                        e.assess(pos,first,opt,result);
                        if (!opt.historical || !e.alternative_extension(pos,first,result)) break;
                        // assess() may have fixed a checked root in the
                        // history. Re-score the whole diagram without it.
                        e.history.prior = prior;
                        change(Phase::Historical);
                        e.historical(pos,first,limit,cursor,result,true);
                    }
                } else if (result.exact) {
                    change(Phase::Finishing);
                    e.assess(pos,first,opt,result);
                }
                result.ties_checked = result.exact;
                if (opt.historical) e.explain_history(pos,first,result);
            }
            // Count all other immediate mating checks, including
            // promotion and placement choices. Apply the same futile
            // block rules even if we skipped minimising the whole line.
            if (!result.line.pv.empty()) {
                phase = Phase::Finishing;
                e.budget.progress = {};
                e.history.reset();
                if (!e.bounds.data) e.bounds.reset(64*1024);
                Board last = pos;
                Side side = first;
                for (int i=0; i<result.line.length-1; ++i) {
                    last.play(side,result.line.pv[i]);
                    side = other(side);
                }
                std::vector<Analysis::Finish> finishes;
                MoveList checks;
                last.generate(Attack,checks);
                last.filter_mate_checks(checks);
                for (Move m : checks) {
                    if (m==result.line.pv.back()) continue;
                    Board after = last;
                    after.play(Attack,m);
                    if (e.can(after,Defend,ending(after),0))
                        finishes.push_back({m,after.hand[Attack]!=0});
                }
                result.finishes = std::move(finishes);
            }
            if (opt.thematic && analyze) {
                phase = Phase::Finishing;
                e.explain_blocks(pos,first,limit,result);
            }
        }
    } catch (Stop stop) {
        result.stopped = stop.reason;
        e.path.clear();
    } catch (const std::bad_alloc&) {
        result.stopped = "memory";
    }
    if (!result.stopped.empty()) {
        if (phase==Phase::Historical) result.exact = false;
        if (phase!=Phase::Finishing) result.limited = false;
    }
    result.stats = e.budget.snapshot();
    return result;
}

// The local limit counts the move being compared. If the position cannot
// be solved inside that window, follow the proven tree to a reply that
// actually survives it. Thus even a short alternative to the first check
// can be found regardless of the total length. Once a suffix fits, solve
// it exactly, with the normal material tiebreak and interposition rules.
void Solver::Impl::limited_line(Board b, Side turn, int limit, Cursor cursor, Analysis& result,
                                std::vector<int> upper) {
    const int cap = score(limit);
    struct Reset { bool& flag; ~Reset() { flag = false; } } reset{direct_window};
    direct_window = true;
    // With many pieces in hand, a long sacrifice sequence in the
    // proof can hide a much shorter solution from the initial diagram.
    // Skip the backward pass only after proving the exact line.
    if (!upper.empty() && count(b.occupied)<24 && nonpawn_count(b.hand[Attack])>=4) {
        Result quick;
        if (try_nodes(CheckScout,[&] {
            Board root = b;
            if (can(root,turn,cap,0))
                exact_line(root,turn,optimal(root,turn,cap),quick);
        }) && !quick.pv.empty()) {
            result.line = std::move(quick);
            result.exact = true;
            return;
        }
    }
    // On medium windows, work back from the physical proof. Rival
    // checks often transpose into its suffix. Only completed bounds
    // survive an interrupted pass. The usual forward search still
    // checks every choice on the line actually selected.
    if (!upper.empty()) {
        direct_window = false;
        try_nodes(32'000'000,[&] {
            refine_path(b,turn,result.line,std::move(upper),-2,RefinementLevels,nullptr,cap+1);
        });
    }
    MoveList choices;
    Result best;
    std::vector<std::pair<Key,Hand>> path;
    Result tail;
    int parent = 0;
    for (;;) {
        int i = int(best.pv.size());
        budget.mark("direct",i+1);
        budget.visit(i,&b);
        auto state = std::pair{position_key(b.key,turn),b.hand[Attack]};
        auto repeat = std::find(path.begin(),path.end(),state);
        if (repeat!=path.end()) {
            path.erase(repeat,path.end());
            best.pv.resize(path.size());
            parent = 0;
        }
        window_moves(b,turn,choices);
        bool forced = choices.size==1 && (turn==Attack ||
            (!choices.moves[0].is_drop() && !b.lone_interposition(choices.moves[0])));
        if (!forced && can(b,turn,cap,0)) {
            int value = optimal(b,turn,cap);
            // At an odd limit L this reply survived L plies, but the
            // new principal position mates in L with material left.
            // L+1 with surplus is the weakest resistance among survivors.
            // Test another reply with its own ply charged to the window.
            // Switch at most once here, even when the two replies tie.
            if (parent && turn==Attack && value==cap-1) {
                Board before = b;
                before.undo(Defend,best.pv.back());
                Move replacement{};
                try_nodes(2*CheckScout,[&] {
                    replacement = cursor.alternative(before,parent,best.pv.back(),cap);
                });
                if (replacement) {
                    parent = 0;
                    best.pv.back() = replacement;
                    b = before;
                    b.play(Defend,replacement);
                    continue;
                }
            }
            exact_line(b,turn,value,tail);
            break;
        }
        if (!choices.size || !cursor.proof) throw Stop{"inconsistent variation"};
        parent = turn==Defend && choices.size>1 ? cursor.id : 0;
        Move m = cursor.advance(b,turn,best.pv,choices,cap);
        path.push_back(state);
        best.pv.push_back(m);
        b.play(turn,m);
        turn = other(turn);
    }
    // A long but forced line can be exact. Carry the proof back as long
    // as all rival checks have adequate lower bounds and all rival
    // defences have adequate upper bounds. Reading cached bounds here
    // does not start an over-limit search.
    int unresolved = 0;
    int value = score(tail.length,tail.surplus);
    for (int i=int(best.pv.size())-1; i>=0; --i) {
        auto m = best.pv[i];
        turn = other(turn);
        b.undo(turn,m);
        value += 2;
        window_moves(b,turn,choices);
        bool certain = true;
        for (Move rival : choices) {
            if (rival==m) continue;
            if (unresolved) { certain = false; break; }
            Board child = b;
            child.play(turn,rival);
            const bool attacking = turn==Attack;
            int target = attacking ? value-3 : std::min(cap,value)-2;
            auto proof = at_limit(position_key(child.key,other(turn)),child.hand[Attack],
                                  other(turn),target,1,1);
            if (attacking ? !proof.nomate() : !proof.mate() && !can(child,Attack,target,0)) {
                certain = false;
                break;
            }
        }
        if (!certain) unresolved = i+1;
        if (!unresolved) store_exact(b,turn,value,m.code);
    }
    best.pv.insert(best.pv.end(),tail.pv.begin(),tail.pv.end());
    best.length = int(best.pv.size());
    best.surplus = tail.surplus;
    result.line = std::move(best);
    result.first_unproved = unresolved;
    result.exact = !unresolved;
    result.limited = !result.exact;
    if (unresolved) {
        // A rejoin only needs a short mate on the remaining replies.
        // Keep their search in the window even after a backward pass.
        direct_window = true;
        optimize_variations(b,turn,limit,result);
    }
}
}  // namespace tsume
