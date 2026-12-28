#include "engine.hpp"

namespace tsume {
using namespace search;

// Scan from the mate towards the root. Two tied replies can each reach
// their own late two-ply extension, as in the two forms of the silver
// at ply 188 of Sanretsu. Resolve those before comparing the replies.
bool Solver::Impl::discount_extension(Board b, std::span<const Move> line, int begin,
                                      int offset, bool verified) {
    Side turn = Defend;
    const int n = int(line.size());
    for (int i=n-1; i>=begin; --i) {
        turn = other(turn);
        Move main = line[i];
        b.undo(turn,main);
        if (turn!=Defend || i+4>n) continue;
        budget.mark("extension",offset+i+1,main);
        const int value = score(n-i,true), shorter = score(n-i-2);
        MoveList moves;
        window_moves(b,Defend,moves);
        if (moves.size<2 || !moves.find(main.code)) continue;
        // A candidate dual was scored with its prefix prohibited.
        // Before sharing a discount, prove the local resistance again
        // without those extra restrictions, including the surplus.
        if (!verified && (!can(b,Defend,value,0) || can(b,Defend,value-1,0))) continue;
        std::vector<Move> longer;
        bool clean = false;
        for (Move d : moves) {
            auto active = budget.trial(b,d);
            if ((!verified || d!=main) && futile(b,d,value)) continue;
            Board next = b;
            next.play(Defend,d);
            if (!can(next,Attack,shorter-2,0)) longer.push_back(d);
            else if (!can(next,Attack,shorter-3,0)) clean = true;
        }
        if (!clean || std::find(longer.begin(),longer.end(),main)==longer.end()) continue;
        auto it = std::lower_bound(retraced.begin(),retraced.end(),b.key,
                                    [](const Retraced& r,Key key) { return r.pos.key<key; });
        retraced.insert(it,{b,0,true,std::move(longer)});
        return true;
    }
    return false;
}

// A different check can lead to the same extension on a different
// board. Do not copy the main line's exemptions to the new position.
bool Solver::Impl::alternative_extension(const Board& pos, Side first, Analysis& result) {
    auto& report = result.check;
    if (report.verdict!=Verdict::Incomplete || result.line.surplus) return false;
    report.verdict = Verdict::Unknown;
    history.reset();
    for (const Notice& item : report.findings) {
        if (item.kind!=Finding::Alternative || !item.surplus.value_or(false) ||
            item.length<5 || item.length!=int(item.continuation.size())) continue;
        Board end = pos;
        Side turn = first;
        for (int i=0; i<item.ply-1; ++i) {
            end.play(turn,result.line.pv[i]);
            turn = other(turn);
        }
        for (Move m : item.continuation) {
            end.play(turn,m);
            turn = other(turn);
        }
        if (discount_extension(end,item.continuation,1,item.ply-1,false)) {
            report = {};
            return true;
        }
    }
    report.verdict = Verdict::Incomplete;
    return false;
}

// Only change the resistance used for scoring. DFPN still has to prove
// that every real reply loses. A single exemption changes the game at
// its ancestors, so invalidate all cached scores before using it.
void Solver::Impl::historical(const Board& start, Side first, int limit, const Cursor& guide,
                             Analysis& result, bool refresh) {
    std::vector<Loop> laps;
    std::vector<std::pair<Board,Move>> tested;
    auto restart = [&](std::vector<Retraced> frozen) {
        fresh_scores(start);
        retraced = std::move(frozen);
        checking_retraces = !retraced.empty();
        direct_window = limit<MaxPly-1;
    };

    auto update = [&] {
        const int n = result.line.length;
        restart(std::move(retraced));
        if (n<=limit || limit==MaxPly-1) {
            // A late extension can change the values of hundreds of
            // earlier positions. Rebuild those values from the end of
            // the physical proof, without trusting any previous score.
            if (n>=96 && !guide.upper.empty() && !history.restricted() &&
                std::none_of(retraced.begin(),retraced.end(),[](const Retraced& r) { return r.squares; })) {
                Result best;
                if (try_nodes(32'000'000,[&] {
                    std::vector<Move> verified;
                    int v = refine_path(start,first,guide.physical,guide.upper,-2,RefinementLevels,&verified);
                    exact_line(start,first,v,best,verified);
                })) {
                    result.line = std::move(best);
                    return;
                }
            }
            Board root = start;
            // A shorter ordinary defence can make a previously futile
            // drop effective. Its virtual continuation may still have
            // its own two-ply extension. Recover that line as well.
            int bound = n;
            for (int step=2; !can(root,first,score(bound),0); step*=2) {
                if (bound==limit) {
                    if (guide.proof) return limited_line(start,first,limit,guide,result);
                    throw Stop{"inconsistent historical score"};
                }
                bound = std::min(limit,bound+step);
            }
            int value = optimal(root,first,score(bound));
            Result updated;
            exact_line(root,first,value,updated);
            result.line = std::move(updated);
            result.exact = true;
            result.limited = false;
            result.first_unproved = 0;
        } else {
            limited_line(start,first,limit,guide,result);
        }
    };
    if (refresh) update();

    for (;;) {
        const int n = result.line.length;
        if (!n) break;
        const auto& line = result.line.pv;
        const int begin = std::max(0,n-limit);
        // Collect direct virtual returns along the candidate line. The
        // first visit to a square checks its physical proof independently.
        auto frozen = std::move(retraced);
        retraced.clear();
        prepare_retraces(start,line,first);
        auto direct = std::move(retraced);
        retraced = std::move(frozen);
        bool changed = false;
        Board b = start;
        Side turn = first;
        for (int i=0; i<n; ++i,turn=other(turn)) {
            auto m = line[i];
            if (turn==Defend && m.is_drop()) {
                budget.progress.ply = i+1;
                bool seen = std::any_of(direct.begin(),direct.end(),[&](const Retraced& r) {
                    return (r.squares & bit(m.to())) && same_position(b,r.pos);
                });
                // A virtual drop and take cost zero plies. Their suffix
                // may fit the window even when the physical pair does not.
                bool fits = i>=begin || (i+2>=begin && i+1<n && line[i+1].to()==m.to());
                if (seen) {
                    Board root = b;
                    if (search_root(root,Defend).mate()) changed |= add_retrace(b,m);
                } else if (fits && std::none_of(tested.begin(),tested.end(),[&](const auto& pair) {
                    return pair.second==m && same_position(b,pair.first);
                })) {
                    tested.emplace_back(b,m);
                    // A first lap has no earlier match. Prove the virtual
                    // line with ordinary scoring, including all tied moves
                    // considered by trace_loops, in an isolated table.
                    auto keep = std::move(retraced);
                    restart({});
                    std::vector<ExtensionTrial> trials;
                    auto found = trace_loops(b,m,i+1,{},laps,{}, {},limit,&trials);
                    restart(std::move(keep));
                    for (auto& loop : found) {
                        if (add_retrace(loop.checked_position(),loop.drop)) {
                            changed = true;
                            laps.push_back(std::move(loop));
                        }
                    }
                    // The virtual capture can shift the checking piece to
                    // another square. The continuation after that shift
                    // must earn its own exemption (bushi1-7, R+ on 2a).
                    for (const auto& trial : trials) {
                        if (changed) break;
                        changed = discount_extension(trial.end,trial.line,0,i,false);
                    }
                }
                if (changed) break;
            }
            b.play(turn,m);
        }

        if (!changed && result.line.surplus)
            changed = discount_extension(b,line,begin,0,true);
        if (!changed) break;
        update();
    }
    direct_window = false;
}

// A tied defense may have changed the selected line during verification.
// List only exemptions on the line actually returned to the GUI.
void Solver::Impl::explain_history(Board b, Side turn, Analysis& result) {
    const int n = result.line.length;
    for (int i=0; i<n; ++i,turn=other(turn)) {
        if (turn==Defend) {
            for (auto& r : retraced) {
                if (!r.tested || !same_position(b,r.pos)) continue;
                for (auto m : r.longer)
                    result.accepted.push_back({Finding::TwoLonger,i+1,m,n-i+2,{},true});
                Bits mask = r.squares;
                if (!mask) continue;
                MoveList legal;
                b.generate(turn,legal);
                for (auto m : legal) {
                    if (!m.is_drop() || !(mask & bit(m.to()))) continue;
                    result.accepted.push_back({Finding::Restoration,i+1,m,-1,{}});
                    mask ^= bit(m.to());
                }
            }
        }
        b.play(turn,result.line.pv[i]);
    }
}
}  // namespace tsume
