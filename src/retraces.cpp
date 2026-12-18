#include "engine.hpp"

#include <unordered_map>

namespace tsume {
using namespace search;

// After a checking capture, give the interposed piece back. With a
// complete match to an earlier position, all drops to that square
// can be tested together. Real escapes are checked on first use.
void Solver::Impl::prepare_retraces(Board b, std::span<const Move> line, Side turn) {
    std::unordered_multimap<Key,Board> past;
    MoveList moves, checks;
    for (std::size_t i=0; i<=line.size(); ++i) {
        if (turn==Defend) {
            budget.visit(0,&b);
            b.generate(turn,moves);
            Bits tried = 0, mask = 0;
            for (Move m : moves) {
                if (!m.is_drop() || (tried & bit(m.to()))) continue;
                tried |= bit(m.to());
                Bits allowed = neutral_origins(b);
                b.play(Defend,m);
                b.generate(Attack,checks);
                for (Move take : checks) {
                    if (take.to()!=m.to() || !(allowed & bit(take.from()))) continue;
                    b.play(Attack,take);
                    b.give_back(m.before);
                    Bits ch = b.checkers(Defend);
                    if ((ch & bit(m.to())) || many(ch)) {
                        auto [it,end] = past.equal_range(b.key);
                        for (; it!=end; ++it)
                            if (same_position(it->second,b)) mask |= bit(m.to());
                    }
                    b.reclaim(m.before);
                    b.undo(Attack,take);
                }
                b.undo(Defend,m);
            }
            if (mask) retraced.push_back({b,mask});
            past.emplace(b.key,b);
        }
        if (i==line.size()) break;
        b.play(turn,line[i]);
        turn = other(turn);
    }
    std::sort(retraced.begin(),retraced.end(),[](const Retraced& a,const Retraced& b) {
        return a.pos.key < b.pos.key;
    });
}

int Solver::Impl::discounted_groups() const {
    int groups = 0;
    for (const auto& r : retraced)
        if (r.tested) groups += count(r.squares);
    return groups;
}

// Only after an independent proof that every physical defence loses.
// A different hand can give a different set of exemptions.
bool Solver::Impl::add_retrace(const Board& b, Move drop) {
    auto it = std::lower_bound(retraced.begin(),retraced.end(),b.key,
                                [](const Retraced& r,Key key) { return r.pos.key<key; });
    while (it!=retraced.end() && it->pos.key==b.key && !same_position(it->pos,b)) ++it;
    if (it==retraced.end() || it->pos.key!=b.key)
        it = retraced.insert(it,{b,0,true});
    if (it->squares & bit(drop.to())) return false;
    it->squares |= bit(drop.to());
    it->tested = true;
    return true;
}

Bits Solver::Impl::retraced_squares(const Board& b, int ply) {
    // A deviation is solved with its own prefix restrictions. Replaying
    // the reference loop need not be legal under those restrictions.
    const bool scout = history.avoiding();
    const bool prefix = history.prefix_probe();
    if (history.end>=0 && !scout && !prefix) return 0;
    const Key key = b.key ^ history.salt;
    auto it = std::lower_bound(retraced.begin(),retraced.end(),key,
                                [](const Retraced& r,Key k) { return r.pos.key<k; });
    Bits result = 0;
    for (; it!=retraced.end() && it->pos.key==key; ++it) {
        if (prefix) {
            // An escaping strategy in the private prefix search can be
            // extended to a larger defending reserve or even certify a
            // range of attacking hands. Withhold every candidate drop
            // on this board for ALL hands. This can only make the
            // disproof harder. Do not start a nested search here.
            result |= it->squares;
            continue;
        }
        if (joint || scout) {
            // Only the attacker's easier game inherits exemptions with
            // a stronger hand. This keeps its lower bounds monotone.
            // Every state in the search has the same total material.
            if (!covers(b.hand[Attack],it->pos.hand[Attack]) ||
                !std::equal(it->pos.cell,it->pos.cell+81,b.cell)) continue;
            if (scout) {
                // A private escape test may grant every candidate. Never
                // start another DFPN while this scout's frames are live.
                result |= it->squares;
                continue;
            }
        } else if (!same_position(it->pos,b)) continue;
        if (!it->tested) {
            // This can be reached from a side line before walking back
            // to this ply on the supplied line. Preserve every pending
            // window frame. Never discount a real escape, even on timeout.
            struct Restore {
                int& offset;
                ~Restore() { offset = 0; }
            } restore{frame_offset};
            assert(!frame_offset);
            frame_offset = ply;
            Board copy = it->pos;
            if (!search_root(copy,Defend).mate()) it->squares = 0;
            it->tested = true;
        }
        result |= it->squares;
    }
    return result;
}

// A single optimal route may pass both endpoints of a second circuit.
// Look a short way back for a candidate covering the stalled defence.
// This is particularly useful when several promotions are tied and the
// first optimal line from the later position promotes too soon.
Solver::Impl::LoopTrial Solver::Impl::covering_retrace(const Board& root, const Board& start,
                                                       std::span<const Loop> known,
                                                       std::span<const Move> line) {
    if (line.empty() || history.prior) return {};
    Board earlier = root;
    MoveList replies, takes, moves;
    for (int i=defence_at-2; i>=1 && defence_at-i<=32; i-=2) {
        earlier.undo(Attack,line[i+1]);
        earlier.undo(Defend,line[i]);
        earlier.generate(Defend,replies);
        for (const auto& sample : known) {
            if (earlier.king[Defend]!=sample.virtual_position.king[Defend]) continue;
            Move drop = replies.find(sample.drop.code);
            if (!drop || (line[i].is_drop() && line[i].to()==drop.to())) continue;
            // An already frozen trial must not trigger another restart.
            if (std::any_of(retraced.begin(),retraced.end(),[&](const Retraced& r) {
                    return (r.squares & bit(drop.to())) && same_position(earlier,r.pos);
                })) continue;
            Board after = earlier;
            after.play(Defend,drop);
            after.generate(Attack,takes);
            for (Move take : takes) {
                if (take.to()!=drop.to() || !(neutral_origins(earlier) & bit(take.from()))) continue;
                Board pos = after;
                pos.play(Attack,take);
                pos.give_back(drop.before);
                Bits check = pos.checkers(Defend);
                if (!(check & bit(take.to())) && !many(check)) continue;
                bool seen_start = false, seen_earlier = false;
                for (std::size_t j=0; j<sample.line.size(); ++j) {
                    budget.visit(0,&pos);
                    Side turn = j%2 ? Attack : Defend;
                    pos.generate(turn,moves);
                    Move m = moves.find(sample.line[j].code);
                    if (!m) break;
                    pos.play(turn,m);
                    if (turn!=Attack) continue;
                    seen_start |= same_position(pos,start);
                    seen_earlier |= same_position(pos,earlier);
                    if (seen_start && seen_earlier && same_position(pos,root))
                        return {i+1,drop,std::span(sample.line).first(j+1),defence_at+1};
                }
            }
        }
    }
    return {};
}

// The same checking pattern can occur before a different piece is
// captured. A legal replay is only a reason to try an independent
// minimisation. It grants no exemption and supplies no score bound.
Solver::Impl::LoopTrial Solver::Impl::suggest_retrace(const Board& root, Move principal, int target,
                                                       std::span<const Loop> known,
                                                       std::span<const Move> line) {
    MoveList replies, takes, moves;
    window_moves(root,Defend,replies);
    for (const auto& loop : known) {
        if (loop.virtual_position.king[Defend]!=root.king[Defend]) continue;
        Move drop = replies.find(loop.drop.code);
        if (!drop || (principal.is_drop() && principal.to()==drop.to())) continue;
        Board after = root;
        after.play(Defend,drop);
        if (at_limit(position_key(after.key,Attack),after.hand[Attack],Attack,target-2,1,1).mate())
            continue;
        after.generate(Attack,takes);
        for (Move take : takes) {
            if (take.to()!=drop.to() || !(neutral_origins(root) & bit(take.from()))) continue;
            Board pos = after;
            pos.play(Attack,take);
            pos.give_back(drop.before);
            Bits check = pos.checkers(Defend);
            if (!(check & bit(take.to())) && !many(check)) continue;
            const Board start = pos;
            Side turn = Defend;
            for (std::size_t j=0; j<loop.line.size(); ++j) {
                budget.visit(0,&pos);
                pos.generate(turn,moves);
                Move m = moves.find(loop.line[j].code);
                if (!m) break;
                pos.play(turn,m);
                if (turn==Attack && same_position(pos,root)) {
                    auto longer = covering_retrace(root,start,known,line);
                    if (longer.drop) return longer;
                    return {defence_at+1,drop,std::span(loop.line).first(j+1)};
                }
                turn = other(turn);
            }
        }
    }
    return {};
}

// Any contiguous part of a proved optimal line is optimal with the
// same rules. Locate other checked diagrams on this line and test
// their actual drops and captures. Both endpoints must match exactly.
void Solver::Impl::related_retraces(std::span<const Move> line, std::span<const Retraced> frozen,
                                     std::vector<Loop>& found, std::span<const Move> guide,
                                     int through) {
    if (found.empty() || history.prior || !found.front().via.empty()) return;
    auto basis = found.front();
    const int prefix = int(basis.line.size());
    std::vector<Board> states;
    states.reserve(std::max(basis.line.size(),guide.size())/2+1);
    Board pos = basis.virtual_position;
    states.push_back(pos);
    for (int j=0; j<prefix; j+=2) {
        pos.play(Defend,basis.line[j]);
        pos.play(Attack,basis.line[j+1]);
        states.push_back(pos);
    }
    if (through>basis.ply && guide.size()>basis.line.size() &&
        std::equal(basis.line.begin(),basis.line.end(),guide.begin())) {
        const auto& start = basis.virtual_position;
        Key key = position_key(start.key,Defend);
        const auto& e = bounds.get(key,start.hand[Attack]);
        if (e.matches(key,start.hand[Attack]) && e.low==e.high) {
            // The earlier lap is already certified. Extend just this
            // local copy and retain only complete pairs of optimal moves.
            Board cursor = pos;
            int value = e.high-score(prefix);
            try_nodes(3'200'000,[&] {
                MoveList legal;
                for (int j=prefix; j<int(guide.size()) && value>0; ++j) {
                    Side side = j%2 ? Attack : Defend;
                    generate(cursor,side,legal);
                    Move next = legal.find(guide[j].code);
                    if (!next || principal(cursor,side,value,0,next.code)!=next) break;
                    cursor.play(side,next);
                    value -= 2;
                    basis.line.push_back(next);
                    if (side==Attack) states.push_back(cursor);
                }
            });
        }
    }
    const int size = 2*(int(states.size())-1);
    auto match = [&](const Board& b, int until) {
        for (int j=until; j>=0; j-=2)
            if (same_position(b,states[j/2])) return j;
        return -1;
    };
    // Limit speculative output. A missed opportunity can still be
    // checked normally when it becomes a critical defence.
    int from = size>prefix ? through-1 : basis.ply-1;
    for (int j=basis.ply-1; j<from; ++j) pos.play(Side(j&1),line[j]);
    for (int i=from; i>=1 && found.size()<64; i-=2) {
        if (i!=from) {
            pos.undo(Attack,line[i+1]);
            pos.undo(Defend,line[i]);
        }
        budget.visit(0,&pos);
        int end = match(pos,size);
        if (end<=0) continue;
        bool proved = i==basis.ply-1;
        Bits seen = proved ? bit(basis.drop.to()) : 0;
        if (line[i].is_drop()) seen |= bit(line[i].to());
        for (const auto& r : frozen)
            if (same_position(pos,r.pos)) seen |= r.squares;
        MoveList replies, takes;
        generate(pos,Defend,replies);
        for (Move m : replies) {
            if (!m.is_drop() || (seen & bit(m.to()))) continue;
            seen |= bit(m.to());
            Board after = pos;
            after.play(Defend,m);
            generate(after,Attack,takes);
            for (Move x : takes) {
                if (x.to()!=m.to() || !(neutral_origins(pos) & bit(x.from()))) continue;
                Board start = after;
                start.play(Attack,x);
                start.give_back(m.before);
                Bits ch = start.checkers(Defend);
                if (!(ch & bit(x.to())) && !many(ch)) continue;
                int begin = match(start,end-2);
                if (begin<0) continue;
                // The virtual line does not cover every real defence.
                if (!proved && !search_root(pos,Defend).mate()) return;
                proved = true;
                found.push_back({i+1,m,x,start,{basis.line.begin()+begin,basis.line.begin()+end},{}});
                break;
            }
        }
    }
}

namespace {

// The present checker may have made the same trip earlier, when the
// rest of the board was different. Replay moves only, starting just
// after the capture. Require a complete return in the current game.
// The result includes the capture and is only a proposal for checking.
std::vector<Move> project_laps(Board target, Board start, Move drop, Move take, int ply,
                               std::span<const Move> line, Budget& budget) {
    const int at = ply-1;
    if (at<16 || at>=int(line.size()) || !(at&1)) return {};
    int left = 16'384;
    MoveList moves;
    for (int i=at-2; i>=1 && left; i-=2) {
        if (line[i-1].after()!=take.after() || line[i-1].to()!=take.to()) continue;
        Board pos = start;
        std::vector<Move> plan{take};
        auto play = [&](Move hint) {
            if (!left || plan.size()+1>=MaxPly) return false;
            --left;
            budget.visit(0,&pos);
            Side side = plan.size()%2 ? Defend : Attack;
            pos.generate(side,moves);
            Move m = moves.find(hint.code);
            if (!m) return false;
            pos.play(side,m);
            plan.push_back(m);
            return true;
        };
        for (int j=i; j<at && play(line[j]); ++j) {
            if (!(plan.size()%2) || !same_position(pos,target)) continue;
            int period = int(plan.size())-1;
            if (period<16) break;
            // Each real drop transfers one man to the attacking hand.
            // Recheck every move, including drops and the final sequence.
            int copies = number(target.hand[Defend],drop.before);
            while (copies--) {
                if (!play(drop) || !play(take)) return {};
                for (int k=1; k<=period; ++k) if (!play(plan[k])) return {};
            }
            for (Move m : line.subspan(at)) if (!play(m)) return {};
            return plan;
        }
    }
    return {};
}

} // namespace

// Check the complete proposal backwards. For a virtual capture the
// desired starting position is the child, not the preceding attack.
// Return a piece before the capture, hold the capture fixed and check
// every subsequent ply. If there is no such piece, use ordinary minimax.
int Solver::Impl::check_laps(Board after, std::span<const Move> proposal, bool virtual_take) {
    if (virtual_take) {
        int piece = proposal.front().capture;
        if (!number(after.hand[Attack],piece)) return -2;
        after.give_back(piece);
    }
    SideLine independent(*this);
    VerifyOptions opt;
    opt.optimal_only = true;
    opt.explain = false;
    opt.joint_after += budget.stats.nodes;
    Verification trial;
    int value = -2;
    try_nodes(160'000'000,[&] {
        if (verify_line(after,proposal,opt,trial,nullptr,0,virtual_take))
            value = score(trial.checked,trial.surplus);
    });
    return value;
}

// In the ordinary rules the extra laps can be the very resistance
// which refutes the intended line. Explain it with the real capture.
bool Solver::Impl::explain_laps(const Board& b, std::span<const Move> line, Notice& event) {
    if (rules==Rules::Legal || !event.move.is_drop() || history.restricted() || history.watch ||
        replaying || !retraced.empty()) return false;
    Board after = b;
    after.play(Defend,event.move);
    MoveList moves;
    generate(after,Attack,moves);
    for (Move take : moves) {
        if (take.to()!=event.move.to()) continue;
        Board start = after, target = b;
        start.play(Attack,take);
        target.reclaim(event.move.before);
        auto plan = project_laps(target,start,event.move,take,event.ply,line,budget);
        if (plan.empty()) continue;
        try_nodes(4'000'000,[&] { seed_line(after,Attack,plan,Hint::Supplied); });
        if (!search_root(after,Attack).mate()) return false;
        int value = check_laps(after,plan,false);
        if (value<0) return false;
        event.length = 1+length(value);
        event.surplus = value%2!=0;
        event.continuation.insert(event.continuation.end(),plan.begin(),plan.end());
        return true;
    }
    return false;
}

// A first lap need not have an earlier occurrence on the supplied
// line. Give back the block and solve the virtual game with the ordinary
// rules. A legal route in the real game alone proves no exemption.
std::vector<Verification::RetraceLoop> Solver::Impl::trace_loops(
    Board root, Move drop, int ply, std::span<const Move> via,
    std::span<const Verification::RetraceLoop> prior, std::span<const Move> guide,
    std::span<const Move> recorded, int limit, std::vector<ExtensionTrial>* extensions) {
    budget.mark("retrace",ply,{},drop);
    Board after = root;
    after.play(Defend,drop);
    if (history.earlier(position_key(after.key,Attack),after.hand[Attack])>=0) return {};
    MoveList moves;
    generate(after,Attack,moves);
    for (Move take : moves) {
        if (take.to()!=drop.to() || !(neutral_origins(root) & bit(take.from()))) continue;
        Board pos = after;
        pos.play(Attack,take);
        auto banned = [&](const Board& b) {
            return history.earlier(position_key(b.key,Defend),b.hand[Attack])>=0;
        };
        if (banned(pos)) continue;
        pos.give_back(drop.before);
        Bits ch = pos.checkers(Defend);
        if (!(ch & bit(take.to())) && !many(ch)) continue;
        if (banned(pos)) continue;
        // Several different blocks can lead to the same virtual game.
        // Each prefix of a previously proved optimal line is optimal
        // with these same immutable restrictions. Replay it to this
        // particular target and prove all its real defences separately.
        for (const auto& saved : prior) {
            if (!same_position(pos,saved.virtual_position)) continue;
            Board cursor = pos;
            for (auto it=saved.line.begin(); it!=saved.line.end(); ++it) {
                budget.visit(0,&cursor);
                Side turn = (it-saved.line.begin())%2 ? Attack : Defend;
                cursor.play(turn,*it);
                if (turn!=Attack || !same_position(cursor,root)) continue;
                if (!search_root(root,Defend).mate()) return {};
                return {{ply+int(via.size()),drop,take,pos,
                         {saved.line.begin(),it+1},{via.begin(),via.end()}}};
            }
        }
        std::vector<Move> plan;
        if (!recorded.empty() && guide.empty() && via.empty() &&
            !history.restricted() && !history.watch)
            plan = project_laps(root,pos,drop,take,ply,recorded,budget);
        int value;
        if (limit<MaxPly-1) {
            if (!can(pos,Defend,score(limit),0)) continue;
            value = optimal(pos,Defend,score(limit));
        } else {
            archive.enabled = true;
            if (!plan.empty()) try_nodes(4'000'000,[&] {
                seed_line(pos,Defend,std::span(plan).subspan(1),Hint::Supplied);
            });
            auto proof = initial_proof(pos,Defend);
            archive.enabled = false;
            if (!proof.mate()) continue;
            value = plan.empty() ? -2 : check_laps(after,plan,true);
            if (value<0) value = refine_proof(pos,Defend,proof,-2,RefinementLevels);
        }
        std::vector<Verification::RetraceLoop> found;
        std::vector<Move> path(via.begin(),via.end());
        Board target = root;
        auto preferred = plan.empty() ? guide : std::span<const Move>(plan).subspan(1);
        while (value>0) {
            Verification::RetraceLoop loop{ply,drop,take,pos,{},{}};
            do {
                Side turn = loop.line.size()%2 ? Attack : Defend;
                // Among otherwise tied moves, try the order that
                // restores the diagram first. In particular a pawn may
                // be promoted one lap later without changing the score.
                // principal() still tests optimality at every ply.
                Move want = preferred.empty() ? Move{} : preferred.front();
                Move m = principal(pos,turn,value,0,want.code);
                preferred = m==want ? preferred.subspan(1) : std::span<const Move>{};
                pos.play(turn,m);
                value -= 2;
                loop.line.push_back(m);
                if (turn==Attack && same_position(pos,target)) break;
            } while (value>0);
            if (loop.line.size()%2 || !same_position(pos,target)) {
                // Even without a loop, the virtual game can contain a
                // two-ply extension. Keep the moves for an independent
                // test under the current set of historical exemptions.
                if (extensions && found.empty() && value==-1 && loop.line.size()>=4)
                    extensions->push_back({pos,loop.line});
                // The first optimal line can spend a piece or promote
                // early. On short solutions also try ties that keep
                // every man on the board and can restore the diagram.
                if (loop.line.size()>64) break;
                value += 2*int(loop.line.size());
                pos = loop.virtual_position;
                loop.line.clear();
                int left = 128;
                auto returns = [&](auto&& self, Side turn) -> bool {
                    if (turn==Defend && same_position(pos,target)) return true;
                    if (value<=0 || left<=0) return false;
                    --left;
                    budget.visit(0,&pos);
                    for (Move m : optimal_moves(pos,turn,value)) {
                        if (m.is_drop() || m.capture || m.promotes()) continue;
                        pos.play(turn,m);
                        loop.line.push_back(m);
                        value -= 2;
                        if (self(self,other(turn))) return true;
                        value += 2;
                        loop.line.pop_back();
                        pos.undo(turn,m);
                    }
                    return false;
                };
                if (!returns(returns,Defend)) break;
            }
            if (!found.empty()) {
                // The previous block and real capture led to this
                // lap's virtual start. This is therefore also a legal
                // way to reach its checked position from the main line.
                path.insert(path.end(),loop.line.begin(),loop.line.end());
            }
            if (!search_root(target,Defend).mate()) break;
            loop.via = path;
            loop.ply += int(path.size());
            assert(same_position(loop.checked_position(),target));
            found.push_back(std::move(loop));

            // If optimal play continues through the same real block
            // and capture, the *new* child has a known exact value. It
            // can be the virtual start of the next lap, with one more
            // attacking piece. Check the whole lap separately. Never
            // grant discounts merely on the basis of hand dominance.
            if (value<=4 || number(target.hand[Defend],drop.before)<2 ||
                principal(pos,Defend,value,0,drop.code)!=drop) break;
            pos.play(Defend,drop);
            if (principal(pos,Attack,value-2,0,take.code)!=take) break;
            pos.play(Attack,take);
            value -= 4;
            target.reclaim(drop.before);
            Board test = target;
            MoveList replies;
            generate(test,Defend,replies);
            if (!replies.find(drop.code)) break;
            test.play(Defend,drop);
            if (history.earlier(position_key(test.key,Attack),test.hand[Attack])>=0) break;
            generate(test,Attack,replies);
            if (!replies.find(take.code)) break;
            test.play(Attack,take);
            if (banned(test)) break;
            test.give_back(drop.before);
            if (!same_position(pos,test)) break;
            path.insert(path.end(),{drop,take});
        }
        if (!found.empty()) return found;
    }
    return {};
}

// Changing the history or the frozen set invalidates both tables.
// Keep the caller's deadlines, cumulative counters and node budget.
void Solver::Impl::fresh_scores(const Board& pos) {
    auto saved = budget;
    auto prefix = history.prior;
    start(pos,saved.limits,true,rules);
    budget = saved;
    budget.new_pass();
    history.prior = std::move(prefix);
}

// Look for a delayed return on a longer defence or when a known
// circuit could explain an expensive alternative. Each new exemption
// changes the game, so restart the entire verification with fresh tables.
// Deadlines, node counts and the immutable prefix cover all passes in
// the ordinary game. Never allocate a second solver for this purpose.
bool Solver::Impl::verify_recorded(const Board& initial, std::span<const Move> source,
                                    const VerifyOptions& opt, Verification& report, Alternative* pending,
                                    bool fixed_first) {
    int trial_before = MaxPly;
    for (;;) {
        Notice event{};
        std::span<const Move> guide;
        int through = 0;
        try {
            if (verify_line(initial,source,opt,report,pending,trial_before,fixed_first)) return true;
            if (!opt.ignore_retraces || report.findings.empty() ||
                report.findings.back().kind!=Finding::LongerDefense) return false;
            event = std::move(report.findings.back());
            report.findings.pop_back();
        } catch (LoopTrial probe) {
            event.ply = probe.ply;
            event.move = probe.drop;
            guide = probe.guide;
            through = probe.through;
        }
        Board root = initial;
        for (int i=0; i<event.ply-1; ++i) root.play(Side(i&1),report.line[i]);
        auto frozen = std::move(retraced);
        std::vector<Verification::RetraceLoop> found;
        try {
            if (event.move.is_drop()) {
                fresh_scores(root);
                auto prove = [&] {
                    found = trace_loops(root,event.move,event.ply,{},report.retrace_loops,guide,report.line);
                    related_retraces(report.line,frozen,found,guide,through);
                };
                // A remote part of a long chase may no longer share a
                // single board with the fixed history. Try to establish
                // that in the *same* search as the ordinary minimisation.
                // Even a different hand at an observed board invalidates
                // this trial. No partial score or variation can survive.
                if (history.prior) {
                    struct Watch {
                        History& h;
                        std::shared_ptr<const History> saved;
                        explicit Watch(History& h) : h(h), saved(std::move(h.prior)) {
                            h.watch = saved.get();
                        }
                        ~Watch() {
                            h.watch = nullptr;
                            h.prior = std::move(saved);
                        }
                    };
                    try {
                        Watch watch(history);
                        history.inspect(position_key(root.key,Defend));
                        prove();
                    } catch (PrefixOverlap) {
                        found.clear();
                        fresh_scores(root);
                        prove();
                    }
                } else prove();
            }
            if (found.empty() && guide.empty()) {
                // A king flight can also lengthen the solution solely
                // because of a subsequent block. Inspect the optimal
                // resistance even in brief mode. Reapply exactly the
                // exemptions that were active when the conflict arose.
                Board child = root;
                child.play(Defend,event.move);
                fresh_scores(child);
                retraced = frozen;
                budget.mark("counterexample",event.ply,report.line[event.ply-1],event.move);
                archive.enabled = true;
                auto proof = initial_proof(child,Attack);
                archive.enabled = false;
                if (proof.nomate()) event.kind = Finding::Escape;
                else {
                    int exact = refine_proof(child,Attack,proof,-2,RefinementLevels);
                    Result reply;
                    exact_line(child,Attack,exact,reply);
                    event.length = 1+length(exact);
                    event.surplus = exact%2!=0;
                    event.continuation.insert(event.continuation.end(),reply.pv.begin(),reply.pv.end());
                    // Prefer a return visible on the real path. Its
                    // absence is inconclusive: the virtual take may
                    // change a later check or even the king's flight.
                    auto pv = std::span<const Move>(event.continuation);
                    std::vector<Board> states{root};
                    for (int i=0; i<int(pv.size()); ++i) {
                        Board b = states.back();
                        b.play(i&1 ? Attack : Defend,pv[i]);
                        states.push_back(b);
                    }
                    std::vector<int> likely, other;
                    for (int i=2; i<int(pv.size()); i+=2) {
                        if (!pv[i].is_drop()) continue;
                        Board again = states[i];
                        again.reclaim(pv[i].before);
                        bool seen = false;
                        for (int j=i+4; j<int(states.size()); j+=2)
                            if (same_position(again,states[j])) { seen = true; break; }
                        (seen ? likely : other).push_back(i);
                    }
                    likely.insert(likely.end(),other.begin(),other.end());
                    for (int i : likely) {
                        fresh_scores(states[i]);
                        found = trace_loops(states[i],pv[i],event.ply,pv.first(i),report.retrace_loops);
                        if (!found.empty()) break;
                    }
                }
            }
        } catch (Stop) {
            retraced = std::move(frozen);
            throw;
        }
        // An unsuccessful trial says nothing about the actual defence.
        // Recheck it normally on the next pass without proposing it again.
        if (found.empty() && !guide.empty()) trial_before = std::max(through,event.ply);
        if (found.empty() && guide.empty()) {
            retraced = std::move(frozen);
            if (!opt.explain) {
                event.continuation.resize(1);
                event.length = -1;
                event.surplus.reset();
            }
            report.findings.push_back(std::move(event));
            return false;
        }
        fresh_scores(initial);
        retraced = std::move(frozen);
        auto& loops = report.retrace_loops;
        std::size_t bytes = 0;
        auto size = [](const Verification::RetraceLoop& l) {
            return sizeof(l)+sizeof(Move)*(l.via.capacity()+l.line.capacity());
        };
        for (const auto& l : loops) bytes += size(l);
        for (auto& lap : found) {
            if (!add_retrace(lap.checked_position(),lap.drop)) {
                if (&lap==&found.front()) throw Stop{"inconsistent retrace"};
                continue;
            }
            if ((bytes+=size(lap))>(32u<<20)) throw Stop{"retrace output limit"};
            loops.push_back(std::move(lap));
        }
        auto keep = std::move(loops);
        report = {};
        report.retrace_loops = std::move(keep);
    }
}

}  // namespace tsume
