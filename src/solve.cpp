#include "engine.hpp"

namespace tsume {
using namespace search;

namespace {
// Only emit moves we can replay from the GUI position.
std::vector<Move> current_path(Board b, Side turn, std::span<const Move> path,
                               const History* prior) {
    std::vector<Move> line;
    MoveList legal;
    for (Move next : path) {
        if (!next) break;
        b.generate(turn,legal);
        auto m = legal.find(next.code);
        if (!m || m.before!=next.before || m.capture!=next.capture) break;
        b.play(turn,m);
        turn = other(turn);
        if (prior && prior->find(position_key(b.key,turn),b.hand[Attack],prior->end)>=0) break;
        line.push_back(m);
    }
    return line;
}

// While walking back towards the root, the prefix is still a proposal.
// Update its suffix only if we can replay the line all the way to mate.
// Do not change the search tables or the answer that stop would return.
template<class Finish>
std::span<const Move> preview(Board b, Side turn, std::span<const Move> guide, int prefix,
                              Bounds& scores, const History* prior, std::vector<Move>& shown,
                              int& confirmed, Finish&& finish) {
    if (prefix<=0 || prefix>int(guide.size()) || !scores.data) return guide;
    if (int(shown.size())<prefix || !std::equal(guide.begin(),guide.begin()+prefix,shown.begin())) {
        shown.assign(guide.begin(),guide.end());
        confirmed = 0;
    }
    if (confirmed==prefix) return shown;
    auto seen = std::make_unique<History>();
    for (int i=0; i<prefix; ++i) {
        seen->add(i,position_key(b.key,turn),b.hand[Attack]);
        b.play(turn,guide[i]);
        turn = other(turn);
    }
    std::vector<Move> trial(guide.begin(),guide.begin()+prefix);
    int remaining = Infinity;
    MoveList legal;
    for (;;) {
        const auto key = position_key(b.key,turn);
        const auto hand = b.hand[Attack];
        if ((prior && prior->find(key,hand,prior->end)>=0) || seen->find(key,hand,MaxPly)>=0)
            break;
        const auto& e = scores.get(key,hand);
        if (remaining==Infinity) {
            if (!e.matches(key,hand) || e.low!=e.high || e.high>=Infinity ||
                prefix+length(e.high)>=MaxPly) break;
            remaining = e.high;
        }
        if (remaining<=0) {
            if (turn==Defend && remaining==ending(b)) {
                shown.swap(trial);
                confirmed = prefix;
            }
            break;
        }
        seen->add(int(trial.size()),key,hand);
        b.generate(turn,legal);
        // At a positive exact value, a sole legal move must count.
        Move next = legal.size==1 ? legal.moves[0] : Move{};
        // Possible scores come in pairs. The previous possible mate
        // length is two plies shorter, so a bound in the gap suffices.
        const int goal = remaining-2;
        const int previous = goal-(goal%2 ? 3 : 1);
        const int following = goal+(goal%2 ? 1 : 3);
        for (Move m : legal) {
            auto k = position_key(b.key_after(turn,m),other(turn));
            auto h = turn==Attack ? b.hand_after(turn,m) : hand;
            const auto& child = scores.get(k,h);
            if (!child.matches(k,h)) continue;
            // At an exact position one inequality suffices for a normal
            // move. A discounted interposition need not have that value.
            if (child.low>goal || child.high<goal) continue;
            if (turn==Attack ? child.high>=following : child.low<=previous) continue;
            if (turn==Defend && (m.is_drop() || b.lone_interposition(m)) &&
                child.high>=following) continue;
            if (!next) next = m;
            if (e.matches(key,hand) && m.code==e.best) { next = m; break; }
        }
        if (!next && turn==Attack && remaining<=2) next = b.mate_one(legal);
        if (!next) {
            // Short-mate tests need not leave individual moves cached.
            // Only use a separately confirmed ending with the same score.
            Result tail;
            if (prior || remaining>score(10) || !finish(b,turn,remaining,tail)) break;
            for (Move m : tail.pv) {
                trial.push_back(m);
                b.play(turn,m);
                turn = other(turn);
                auto k = position_key(b.key,turn);
                if (seen->find(k,b.hand[Attack],MaxPly)>=0) return shown;
                seen->add(int(trial.size()),k,b.hand[Attack]);
            }
            shown.swap(trial);
            confirmed = prefix;
            break;
        }
        trial.push_back(next);
        b.play(turn,next);
        turn = other(turn);
        remaining -= 2;
    }
    return shown;
}

// A proof can repeat the same chase once per interposition left in hand.
// Look for two successive gains on the same board. Exchanges (e.g. a
// pawn spent to win a knight) are common in genuinely long compositions.
// This is only a reason to try a shorter window, never to discard a move.
bool repeated_gains(Board b, Side turn, std::span<const Move> path) {
    if (path.size()<96) return false;
    std::array<StateKey,128> seen;
    int n = 0;
    for (Move m : path) {
        if (turn==Attack) {
            if (n==int(seen.size())) break;
            Hand h = b.hand[Attack];
            int gains = 0;
            for (int j=n-1; j>=0; --j) {
                auto old = seen[j];
                if (old.key==b.key && old.hand!=h && covers(h,old.hand)) {
                    if (++gains==2) return true;
                    h = old.hand;
                }
            }
            seen[n++] = {b.key,b.hand[Attack]};
        }
        b.play(turn,m);
        turn = other(turn);
    }
    return false;
}
}  // namespace

Analysis Solver::run(const Board& pos, Side first, std::span<const Board> prefix,
                     const Options& opt, Limits limits, const Reporter& report, Previous* previous) {
    pos.validate(first);
    Analysis result;
    auto& e = *impl_;
    const bool analyze = opt.optimal || opt.complete;
    const int limit = opt.complete ? MaxPly-1 : opt.limit;
    // Keep the full proof table until the strategy has been recovered.
    e.start(pos,limits,false,opt.thematic ? Rules::Thematic : Rules::Tsume);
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
    std::vector<Move> shown;
    int confirmed = 0;
    auto finish = [&](Board b, Side turn, int goal, Result& line) {
        // At most 1/512 of a reporting interval. This is display work
        // only and cannot influence replacement or stop the real search.
        try {
            auto scratch = std::make_unique<Impl>(1);
            scratch->start(b,{4096,0,limits.stop},true,e.rules);
            scratch->direct_window = true;
            if (!scratch->can(b,turn,goal,0) || scratch->can(b,turn,goal-1,0)) return false;
            scratch->exact_line(b,turn,goal,line);
            return true;
        } catch (Stop) {
            return false;
        } catch (const std::bad_alloc&) {
            return false;
        }
    };
    // A proposed strategy may still be awaiting its prefix check.
    // Apply the GUI history to live variations throughout that trial.
    Budget::Observer callback = [&, prior=e.history.prior](const Stats& stats, const Progress& p) {
        if (phase!=Phase::Solving) {
            std::span<const Move> line = result.line.pv;
            // A tied defence may lead to a different board at the
            // announced ply. Keep the PV and the move on the same line.
            const auto* candidate = e.budget.candidate;
            if (phase==Phase::Verifying && candidate &&
                candidate->size()+e.budget.line_offset==line.size()) {
                line = *candidate;
                if (e.budget.line_offset) {
                    shown.assign(1,e.budget.initial_reply);
                    shown.insert(shown.end(),line.begin(),line.end());
                    line = shown;
                }
            }
            if (phase==Phase::Optimizing && !result.exact) {
                if (!e.budget.guide.empty())
                    line = preview(pos,first,e.budget.guide,p.ply,e.bounds,prior.get(),
                                   shown,confirmed,finish);
                // Keep the improved suffix during exact reconstruction.
                // A completed limited pass has its own, more recent line
                // even when it did not use a shortcut.
                else if (confirmed && !result.limited)
                    line = shown;
                // An exact score can be known before we have recovered
                // its entire line. Until then identify the first fork
                // from the displayed PV, as in the limited search.
                if (candidate) {
                    for (std::size_t i=0; i<std::min(line.size(),candidate->size()); ++i) {
                        if (line[i]==(*candidate)[i]) continue;
                        Progress fork = p;
                        fork.bound_ply = 0;
                        fork.ply = int(i)+1;
                        fork.main = line[i];
                        fork.branch = (*candidate)[i];
                        return report(phase,stats,fork,line,result);
                    }
                }
            }
            report(phase,stats,p,line,result);
            return;
        }
        auto path = std::span(e.search_path).first(std::min(p.depth,64));
        auto line = current_path(pos,first,path,prior.get());
        report(phase,stats,p,line,result);
    };
    if (report) e.budget.observer = &callback;
    e.budget.progress = {};
    e.budget.interval = e.budget.next_report = 1u<<21;
    struct Detach {
        Impl& e;
        ~Detach() {
            e.budget.observer = nullptr;
            e.checking_retraces = false;
        }
    } detach{e};
    auto change = [&](Phase next) {
        phase = next;
        e.budget.progress = {};
        shown.clear();
        confirmed = 0;
        // Announce the proved line before listing tied replies, even
        // when the entire search fits between two periodic updates.
        if (report && (phase==Phase::Optimizing || phase==Phase::Verifying ||
                       phase==Phase::Finishing))
            report(phase,e.budget.snapshot(),{},result.line.pv,result);
    };
    try {
        // The first call to dfpn visits the root and polls for a stop.
        // Counting it here too would shift the table growth schedule.
        Board b = pos;
        b.search_ply = 0;
        e.archive.enabled = true;
        const bool symmetric_prefix = std::all_of(prefix.begin(),prefix.end(),
            [](const Board& p) { return p.symmetric(); });
        e.fold_checks = symmetric_prefix;
        std::optional<Value> opening;
        Impl::CheckedProof checked;
        if (opt.complete) previous = nullptr;
        if (previous && *previous) {
            auto v = (*previous)->hint(b,first,MaxPly-1);
            if (v.mate()) {
                e.try_nodes(8'000'000,[&] {
                    e.confirm_prefix(b,first,v,e.history.prior.get(),checked,previous->get());
                });
                if (checked.graph) {
                    opening = v;
                    previous = nullptr; // Keep the whole strategy for other branches too.
                }
            }
        }
        if (!opening) opening = e.initial_proof(b,first);
        e.fold_checks = false;
        if (opening && opening->nomate()) {
            if (first==Defend) {
                MoveList replies;
                b.generate(Defend,replies);
                result.escape = replies.find(opening->best);
                if (!result.escape) throw Stop{"inconsistent escape"};
            }
            result.status = Status::NoMate;
            if (opt.complete) result.check.verdict = Verdict::Incomplete;
        } else {
            Impl::Cursor cursor;
            std::vector<int> upper;
            bool refining = false;
            if (opening) {
                auto proof = *opening;
                if (!proof.mate()) throw Stop{"no decision"};
                // Rebuilding the same continuation separately for each
                // allocation of captured pieces can dwarf the search itself.
                // Check the compact graph with the actual history first.
                if (!opt.complete && e.history.prior && !checked.graph)
                    e.try_nodes(8'000'000,[&] { e.confirm_prefix(b,first,proof,e.history.prior.get(),checked); });
                Result raw;
                refining = analyze && (limit==MaxPly-1 || proof.len<=limit);
                // Use the backward pass where a rival check can trigger
                // an escape probe, below the long-window regime of root_window.
                const bool prepare = analyze && !refining && !e.history.restricted() &&
                                     !e.short_chase(score(limit-1)) && limit<48;
                const bool guide = !refining || proof.len>=64;
                e.recover(b,first,proof,raw,guide ? ProofLine::Guide : ProofLine::Longest,
                          (refining || prepare) ? &upper : nullptr,analyze && !refining ? &cursor : nullptr,
                          &checked,previous);
                result.line = std::move(raw);
                result.status = Status::Mate;
                if (analyze) {
                    e.table.reset(true);
                    e.bounds.reset(e.table.capacity*sizeof(Bucket));
                }
            }
            if (analyze) {
                change(Phase::Optimizing);
                if (!result.exact) {
                    Result early;
                    // When the first line is long, try successively wider
                    // short windows before comparing the proof from the leaves.
                    const int ceiling = std::min<int>(limit+1,opening->len);
                    const bool short_probe = ceiling>10+(first==Attack) && opening->len>=16;
                    auto before_laps = [&] {
                        if (!refining || opt.historical || e.history.restricted() ||
                            limit<61 || !repeated_gains(pos,first,result.line.pv)) return false;
                        // Keep this trial independent of the long DFPN continuation.
                        // Charge the final minimisation and replay to the same budget.
                        e.budget.mark("direct",1);
                        struct Reset { bool& flag; ~Reset() { flag = false; } } reset{e.direct_window};
                        e.direct_window = true;
                        bool done = e.try_nodes(8*Impl::CheckScout,[&] {
                            Board trial = pos;
                            int effort = Impl::CheckScout/4;
                            for (int n=30+(first==Attack); n<=61; n+=10) {
                                // Skip the wider probes if even a short
                                // exclusion is expensive on this board.
                                bool won = false;
                                if (!e.try_nodes(effort,[&] { won = e.can(trial,first,score(n),0); }))
                                    return;
                                effort *= 4;
                                if (!won) continue;
                                int value = e.optimal(trial,first,score(n));
                                e.exact_line(trial,first,value,early);
                                break;
                            }
                        });
                        return done && !early.pv.empty();
                    };
                    if (before_laps() ||
                        (short_probe && e.short_solution(pos,first,ceiling,early))) {
                        result.line = std::move(early);
                        result.exact = true;
                    } else if (refining) {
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
                }
                if (opt.historical) {
                    e.wide_window.reset();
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
                e.wide_window.reset();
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
                // Even a proof-only search identifies a reflected check
                // for free if every preceding position is symmetric.
                // With an asymmetric history, leave it to verification.
                bool paired_line = symmetric_prefix && (!opt.complete || result.line.surplus ||
                                                         result.partial_duals);
                for (int i=0; i<result.line.length-1; ++i) {
                    Move m = result.line.pv[i];
                    if (paired_line) {
                        paired_line = last.symmetric();
                        if (paired_line && side==Attack && m!=m.mirrored() &&
                            std::none_of(result.check.findings.begin(),result.check.findings.end(),
                                [&](const Notice& n) {
                                    return n.ply==i+1 && n.move==m.mirrored() &&
                                           n.kind==Finding::SymmetricChoice;
                                }))
                            result.accepted.push_back({Finding::SymmetricChoice,i+1,m.mirrored(),-1,{}});
                    }
                    last.play(side,m);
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
                    if (!e.can(after,Defend,ending(after),0)) continue;
                    bool mirrored = last.symmetric() && (m==result.line.pv.back().mirrored() ||
                        std::any_of(result.check.findings.begin(),result.check.findings.end(),
                            [&](const Notice& n) {
                                return n.ply==result.line.length && n.move==m &&
                                       n.kind==Finding::SymmetricChoice;
                            }));
                    finishes.push_back({m,after.hand[Attack]!=0,mirrored});
                    // A principal mate with surplus is already incomplete.
                    // Its other immediate surplus mates are still duals.
                    if (opt.complete && opt.dual_limit && result.line.surplus &&
                        !mirrored && after.hand[Attack] && ++result.check.duals==opt.dual_limit) {
                        result.partial_duals = true;
                        break;
                    }
                }
                result.finishes = std::move(finishes);
            }
            if (opt.thematic && analyze && !result.partial_duals) {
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

// A long first proof can hide a short mate. In an open position it
// can take much less work to prove a mate in 13 than the same mate
// within 31. Retain only completed bounds if this optional pass stalls.
bool Solver::Impl::short_solution(const Board& pos, Side turn, int ceiling, Result& result, int nodes) {
    if (ceiling<=10+(turn==Attack)) return false;
    budget.mark("direct",1);
    assert(!wide_window);
    wide_window = std::make_unique<WideOrder>();
    int win = 0;
    try_nodes(nodes,[&] {
        Board copy = pos;
        for (int n=10+(turn==Attack); n<ceiling; n+=2) {
            if (can(copy,turn,score(n),0)) {
                win = score(n);
                break;
            }
        }
    });
    wide_window.reset();
    if (!win) return false;
    Board b = pos;
    int value = optimal(b,turn,win);
    exact_line(b,turn,value,result);
    return true;
}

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
    // survive an interrupted pass. Compare the whole strategy below.
    if (!upper.empty()) {
        direct_window = false;
        const auto start = budget.stats.nodes;
        int value = Infinity;
        bool compared = try_nodes(32'000'000,[&] {
            value = refine_path(b,turn,result.line,upper,-2,RefinementLevels,nullptr,cap+1);
        });
        bool proved = compared && value<=cap;
        std::vector<Move> verified;
        // cap+1 is only a lower bound. Even if the proof has no extra
        // interpositions, some probes may have ruled out rival checks
        // at all lengths. Reuse that evidence in a short second pass.
        // Only a completed comparison without the ceiling is exact.
        if (compared && value==cap+1 && !history.restricted()) {
            auto allowance = std::min<std::uint64_t>(CheckScout,(budget.stats.nodes-start)/4);
            proved = allowance && try_nodes(allowance,[&] {
                value = refine_path(b,turn,result.line,std::move(upper),-2,0,&verified);
            });
            if (proved && value<=cap) throw Stop{"inconsistent proof bounds"};
        }
        if (proved) {
            Result best;
            exact_line(b,turn,value,best,verified);
            result.line = std::move(best);
            result.exact = true;
            return;
        }
    }
    if (result.line.length>=64) direct_window = true;
    reduce_strategy(b,turn,limit,cursor,result);
}
}  // namespace tsume
