#include "engine.hpp"
#include "ray.hpp"

namespace tsume {
using namespace search;

// Depend on the line proof, not just the innermost search path. Even
// the root of this window is not allowed to discharge the assumption.
Value LineProof::tentative(int limit) {
    auto v = Value::lose(0);
    v.len = std::uint16_t(limit+2);
    v.lo = v.hi = 0;
    return v;
}

// Prove a *lower* bound in a game made easier for the attacker. At a
// drop the neutral capture is an option (for immediate mate only
// when this is the first square and there are no board replies).
// Otherwise if the king could take the checker back or move away,
// and no other man can take, allow a free capture without proving
// that the recapture variation is short. Other king flights still
// have to work with the block returned. At a board block the original
// checker may take for free without establishing a
// common continuation. Another man may take for free only for mate.
// Removing defending hand pieces cannot hurt the attacker in this game:
// there are fewer replies and possibly more eligible moving blocks.
//
// Start with a single attack. If its disproof needs a return to a prior
// diagram, enlarge the interval to include that position. Suppose some
// claim in a closed interval failed. Choose a false claim with the least
// actual score, breaking ties by the shortest physical proof. An earlier
// diagram used in its refutation would then be another false claim with
// a smaller score or a shorter proof. Each attack spends a ply. For an
// ordinary defence, its recorded child would already be a smaller false
// claim. Free takes at recorded interpositions are checked separately.
int Solver::Impl::prove_line_bounds(Board b, int last, std::span<const Move> line, int claim,
                                    bool entire, int repeat_end) {
    assert(!(last&1) && !joint && rules!=Rules::Legal && history.end<0);
    assert(!repeat_end || (entire && repeat_end<=last && !history.prior && retraced.empty()));
    // Only the moves up to 'last' matter. With a raw proof as the guide,
    // the far end of the line can have a completely different score.
    assert(last>=0 && last<int(line.size()) && claim+score(last)<Infinity);
    LineProof group{last,last,last,claim+score(last)};
    // The caller may need a bound on the first position of a new
    // variation, with no known lower bound anywhere along that route.
    if (entire) group.first = 0;
    // Near the end of a long chase, a check may depend on a position
    // hundreds of plies earlier. Only request what its detour needs.
    // Keep the linear proof for the bulk of the chase, where closing
    // one interval at full strength pays for many subsequent checks.
    std::vector<std::int16_t> requests;
    if (!entire && !history.prior && last>=96 && claim<=score(90)) {
        requests.assign(last+1,-1);
        requests[last] = std::int16_t(claim);
        group.requests = requests;
    }
    struct Reset {
        Impl& e;
        bool trace;
        ~Reset() {
            e.joint = nullptr;
            if (trace) {
                auto& p = e.budget.progress;
                p.bound_ply = p.bound_score = 0;
                p.bound_main = p.bound_trial = {};
            }
        }
    } reset{*this,budget.observer && !entire && !replaying};
    joint = &group;
    auto prove = [&](Board pos) {
        for (int i=last; i>=group.first; --i) {
            group.at = i;
            Move m = line[i];
            Side side = Side(i&1);
            if (i<last) pos.undo(side,m);
            if (i<last && !group.requests.empty()) {
                if (group.claim(i)<=-1) continue;
                const auto& n = history.nodes[i];
                Hand tag = n.hand | LineProof::Tag;
                const auto& w = bounds.get(n.key,tag);
                if (w.matches(n.key,tag) && w.low>=group.claim(i)) continue;
            }
            int limit = group.claim(i)-1;
            if (reset.trace) {
                auto& p = budget.progress;
                p.bound_ply = pos.search_ply+1;
                p.bound_score = limit+1;
                p.bound_main = m;
                p.bound_trial = {};
            }
            if (side==Attack) {
                if (i<last && !group.requests.empty() && !replaying && defence_at<0 &&
                    !history.watch && !checking_retraces &&
                    retraced.empty() && group.claim(i)>=score(12))
                    resist_sacrifice(pos,line.subspan(i),group.full-score(i+2));
                if (i<repeat_end && (!i || line[i-1].is_drop())) {
                    // The alternatives to taking a repeated pawn block
                    // often share long continuations. Start a full window
                    // for each check, and after a forced king reply start
                    // directly at the following attack. Only the ordinary
                    // cost is at issue here. The preceding drop also has
                    // its own test for every free capture below.
                    MoveList checks;
                    pos.generate(Attack,checks);
                    for (Move x : checks) {
                        auto active = budget.trial(pos,x);
                        Board q = pos;
                        q.play(Attack,x);
                        MoveList replies;
                        q.generate(Defend,replies);
                        if (replies.size==1 && replies.moves[0].before==King) {
                            q.play(Defend,replies.moves[0]);
                            if (can(q,Attack,limit-4,0)) return false;
                        } else if (can(q,Defend,limit-2,0)) return false;
                    }
                } else if (can(pos,Attack,limit,0)) return false;
            } else if (longer_reply(pos,m)) {
                // The physical guide may use a discounted defence.
                if (can(pos,Defend,limit,0)) return false;
            } else if (m.is_drop() && (retraced.empty() || !(retraced_squares(pos) & bit(m.to())))) {
                bool shared;
                if (!free_capture(pos,m,limit,0,Inf,Inf,0,shared).nomate()) return false;
            } else if (m.is_drop() || pos.lone_interposition(m)) {
                // A recorded block may be absent in this easier game.
                // Prove the lower bound without relying on that reply.
                if (can(pos,Defend,limit,0)) return false;
            }
        }
        return true;
    };
    if (!prove(b)) {
        // The raw guide may contain a shortcut before the last attack.
        // A return from that attack has already paid for some plies.
        // Try weakening all earlier claims by the smallest margin seen.
        // The margin is only a hint: discharge every obligation afresh,
        // including the last attack, with the new thresholds.
        if (entire || !group.requests.empty() || group.at==last || claim<score(96) ||
            group.slack<=0 || group.slack==Infinity)
            return last+1;
        group = {last,last,last,claim+score(last),std::min(group.slack,claim-1)};
        if (!prove(b)) return last+1;
    }
    // All dependent windows are now closed. Only the claimed lower
    // bounds transfer. No relaxed win may certify an actual mate.
    joint = nullptr;
    for (int i=group.first; i<=last; ++i) {
        if (group.claim(i)<=-1) continue;
        auto v = Value::lose(0);
        v.len = std::uint16_t(group.claim(i)+1);
        v.best = line[i].code;
        const auto& n = history.nodes[i];
        store_limit(n.key,n.hand,group.claim(i)-1,v,65535);
        store_limit(n.key,n.hand|LineProof::Tag,group.claim(i)-1,v,65535);
    }
    // The caller uses a linear bound of slope -2. A reduced interval
    // proves that full bound only at its last attack.
    return group.reduction || !group.requests.empty() ? last : group.first;
}

// A check can be played on the king's destination instead of next to
// it, changing who owns the checker for the rest of the chase. Even if
// the same moves remain legal, no bound transfers across that change.
// Rebuild a lower bound for the altered line with its own assumptions.
void Solver::Impl::resist_sacrifice(const Board& pos, std::span<const Move> line, int goal) {
    assert(joint && !history.prior && !replaying && defence_at<0 && line.size()>=3);
    if (goal<score(18) || goal>score(90) || line[0].is_drop() || line[1].before!=King) return;
    // Work to the end of the original window, even if the current
    // detour only needs a few plies. This often discharges the check
    // when it comes up again in the main line.
    const int last = (goal-1)/score(2)*2;
    if (last+2>=int(line.size())) return;
    MoveList checks, legal;
    pos.generate(Attack,checks);
    for (Move x : checks) {
        Move main = line[0];
        if (x.is_drop() || x.from()!=main.from() || x.to()==main.to() ||
            x.promotes()!=main.promotes() ||
            (line[1].to()!=x.to() && line[1].to()!=main.to())) continue;
        auto active = budget.trial(pos,x);
        Board checked = pos;
        checked.play(Attack,x);
        Key key = position_key(checked.key,Defend);
        Hand h = checked.hand[Attack];
        auto tag = h | LineProof::Tag;
        const auto& known = bounds.get(key,tag);
        if (known.matches(key,tag) && known.low>=goal+2) continue;
        checked.generate(Defend,legal);
        Move reply = legal.find(line[1].code);
        if (!reply || scout(checked,Defend,0,120'000,Inf).nomate()) continue;

        struct Restore {
            Impl& e;
            LineProof* group;
            ~Restore() { e.joint = group; }
        } restore{*this,joint};
        joint = nullptr;
        SideLine local(*this);
        // Recreate every move, including the changed capture flags.
        std::vector<Move> tail;
        tail.reserve(last+1);
        checked.play(Defend,reply);
        for (int i=0; i<=last; ++i) {
            auto turn = Side(i&1);
            checked.generate(turn,legal);
            Move actual = legal.find(line[2+i].code);
            if (!actual) break;
            history.add(i,position_key(checked.key,turn),checked.hand[Attack]);
            tail.push_back(actual);
            if (i<last) checked.play(turn,actual);
        }
        if (int(tail.size())<=last) continue;
        bool held = false;
        try_nodes(96'000'000,[&] {
            held = prove_line_bounds(checked,last,tail,goal-score(last),true)==0;
        });
        if (held) {
            // The king move is never a free interposition.
            auto low = Value::lose(0);
            low.len = std::uint16_t(goal+3);
            low.best = reply.code;
            store_limit(key,h,goal+1,low,65535);
            store_limit(key,tag,goal+1,low,65535);
        }
    }
}

// The claim is an upper bound in the real game. A proof in the
// attacker's easier game can also exclude a faster win. If a shortcut
// left a gap in the latter game, give the real comparison an early
// turn. A real lower bound alone never extends the joint interval.
bool Solver::Impl::confirm_attack(const Board& b, int at, std::span<const Move> line,
                                  int claim, int& first, bool try_real, std::uint16_t* witness) {
    first = at+1;
    auto prove = [&] { first = prove_line_bounds(b,at,line,claim); };
    bool better = false;
    auto real = [&] {
        Board copy = b;
        better = can(copy,Attack,claim-1,0,witness);
    };
    if (try_real) {
        if (!try_nodes(2'000'000,prove)) {
            if (try_nodes(2'000'000,real)) return !better;
            prove();
        }
    } else if (!retraced.empty() && claim<score(96) && count(b.occupied)>=32) {
        // A short, crowded ending may refer back to an entire chase in the
        // relaxed game with stronger hands and extra exemptions.
        // A direct test discharges this check alone.
        if (!try_nodes(1'000'000,prove)) {
            if (try_nodes(40'000'000,real)) return !better;
            prove();
        }
    } else prove();
    if (first>at && at>=16 && claim>=score(32) && !replaying && !history.watch &&
        !history.restricted() && defence_at<0 && (!checking_retraces || !retraced.empty()) &&
        std::none_of(retraced.begin(),retraced.end(),[](const Retraced& r) { return r.squares; })) {
        if (try_nodes(1'000'000,real)) return !better;
        bool held = false;
        try_nodes(12'000'000,[&] { held = resist_returns(b,at,line,claim); });
        if (held) return true;
    }
    if (first>at) real();
    return !better;
}

// In the relaxed game even the main check can win too quickly. Keep
// its real lower bound and disprove each remaining check separately.
// A physical disproof may assume that the line cannot be rejoined
// soon enough. Record every such assumption, then prove the necessary
// bounds independently, including the cost of all intervening blocks.
bool Solver::Impl::resist_returns(const Board& b, int at, std::span<const Move> line, int claim) {
    LineProof::Returns hits;
    LineProof trial{at,at,at,claim+score(at)};
    trial.returns = &hits;
    MoveList checks;
    b.generate(Attack,checks);
    for (Move m : checks) {
        Board child = b;
        child.play(Attack,m);
        auto key = position_key(child.key,Defend);
        auto bound = at_limit(key,child.hand[Attack],Defend,claim-3,1,1);
        if (bound.nomate()) continue;
        if (bound.mate()) return false;
        if (m==line[at]) {
            if (can(child,Defend,claim-3,0)) return false;
            continue;
        }
        struct Reset { Impl& e; ~Reset() { e.joint = nullptr; } } reset{*this};
        joint = &trial;
        if (!requires_prefix(child,8'000'000)) return false;
    }
    if (hits.last<0) return true;

    // Prove only the interval between returns. The raw guide beyond
    // the last return can contain a losing defence. Each endpoint
    // must be an attack. A return on ply j needs total - 2*j or less.
    int begin = hits.first & ~1;
    int end = (hits.last+1) & ~1;
    Board pos = b;
    for (int i=at-1; i>=end; --i) pos.undo(Side(i&1),line[i]);
    SideLine scope(*this);
    for (int i=begin; i<=end+1; ++i) {
        const auto& n = scope.previous->nodes[i];
        history.add(i-begin,n.key,n.hand);
    }
    int minimum = std::max(1,hits.total-score(end));
    return prove_line_bounds(pos,end-begin,line.subspan(begin),minimum,true)==0;
}

// Only the outer interval proof may borrow these assumptions. From a
// recorded interposition we require at least one paid ply first.
Value Solver::Impl::line_bound(Key key, Hand h, int limit) {
    for (int i=history.top[key&8191]; i; i=history.nodes[i-1].prev) {
        const auto& n = history.nodes[i-1];
        int j = i-1;
        if (key!=n.key || !joint->supports(j,limit+1)) continue;
        // A fixed prefix forbids only the original hands. A weaker
        // attacking hand may avoid a ban, so borrow an exact match only.
        if (history.prior ? h!=n.hand : !covers(n.hand,h)) continue;
        if (j<=joint->last) {
            joint->require(j,limit+1);
            return LineProof::tentative(limit);
        }
        // Later positions are outside the group. They need a proof
        // already in the auxiliary table, including for a stronger hand.
        Hand tag = window_hand(n.hand);
        const auto& e = bounds.get(key,tag);
        if (e.matches(key,tag) && e.low>limit) {
            auto v = Value::lose(0);
            v.len = std::uint16_t(e.low+1);
            return v;
        }
    }
    return Value::estimate(1,1,h);
}

// The scout starts just after a check, so one ply has already been
// spent. Discount every potentially free block and capture, including
// captures which will later turn out to cost two plies. At a pending
// block allow for the checking capture itself when starting here.
int LineProof::credited(std::span<const Move> replies) {
    int plies = int(replies.size())+1;
    for (std::size_t i=0; i<replies.size(); i+=2) {
        Move block = replies[i];
        if (!block.is_drop() && !block.interposes()) continue;
        if (i+1==replies.size() ||
            (replies[i+1].capture && replies[i+1].to()==block.to())) plies -= 2;
    }
    return plies;
}

Value LineProof::rejoin(const History& history, Key key, Hand h, std::span<const Move> replies) {
    // A return to an unreduced prefix qualifies at every depth, including
    // with fewer attacking resources. After a reduction it may need the
    // plies already spent. In that case keep the whole path dependency.
    int j = history.covering(key,h,at);
    if (j>=0) {
        if (returns) {
            returns->record(j,claim(at)-score(credited(replies)));
        } else {
            int need = claim(at);
            if (j<at && (at==last || !requests.empty())) need -= score(credited(replies));
            if (!supports(j,need)) return Value::estimate(1,1,h);
            require(j,need);
        }
        auto loss = Value::lose(history.nodes[j].hand);
        loss.len = 1;
        if ((returns || claim(j)<claim(at) || (!requests.empty() && j<at)) && !replies.empty()) {
            loss.lo = 0;
            loss.hi = std::uint16_t(replies.size()-1);
        }
        return loss;
    }
    // A later claim must be frozen and strong enough. On a linear
    // interval this requires paying for the whole recorded distance.
    int ply = int(replies.size());
    if (ply && at<last) {
        j = history.covering(key,h,requests.empty() ? std::min(at+ply+1,last) : last);
        if (j>at && (requests.empty() ? j-at<=credited(replies)
                                     : claim(at)-score(credited(replies))<=claim(j))) {
            auto loss = Value::lose(history.nodes[j].hand);
            loss.len = 1;
            // A shortcut may arrive too early. Retain the entire prefix
            // as a GHI dependency until this scout reaches its root.
            loss.lo = 0;
            loss.hi = std::uint16_t(ply-1);
            return loss;
        }
    }
    return Value::estimate(1,1,h);
}

// Try an ordinary unbounded disproof, forbidding returns to this prefix
// and sufficiently late rejoins. Replacing a free take by its real version
// leaves at least as much material and cannot create a new forbidden
// return. If the intermediate attack after a block is itself a return,
// starting with the take there would have an equally short or shorter
// score and a strictly shorter physical proof. Only a disproof is useful.
bool Solver::Impl::requires_prefix(Board b, int effort) {
    // This private disproof assumes downward closure of the forbidden
    // hands. A fixed prefix lacks that property. During a restoration
    // test the scout omits the candidate replies for every hand on
    // their board. Its wins are private to the current assumption.
    if (history.prior) return false;
    int first = joint->first;
    int slack = joint->slack;
    // A failed scout must not extend the list of obligations. Otherwise
    // a later request could mistake a discarded prefix for a live one.
    std::vector<std::int16_t> previous;
    if (!joint->requests.empty()) {
        auto prefix = joint->requests.first(joint->at);
        previous.assign(prefix.begin(),prefix.end());
    }
    struct Reset {
        History& history;
        ~Reset() { history.set(-1); }
    } reset{history};
    history.avoid_prefix();
    b.key ^= history.salt;
    ++budget.stats.return_tests;
    if (scout(b,Defend,1,effort,Inf).nomate()) {
        ++budget.stats.return_cuts;
        return true;
    }
    joint->first = first;
    joint->slack = slack;
    if (!previous.empty()) std::copy(previous.begin(),previous.end(),joint->requests.begin());
    return false;
}

// Does every possible mate after this alternative check exceed limit?
// A detour can join the line hundreds of plies before the end. Test
// whether any proof can avoid all diagrams that would be reached too
// late. Unlike prove_line_bounds(), this test assumes nothing. Include
// only positions with a proved lower bound in the attacker's easier
// game, so both hand dominance and the discount for free takes apply.
bool Solver::Impl::beyond_line(Board b, int limit) {
    assert(!joint && history.end>=0);
    if (!history.remaining() || history.prior || rules==Rules::Legal || !retraced.empty()) return false;
    const int size = history.verified;
    const int offset = LineProof::origin(size,limit);
    LineProof group{offset,size,offset,score(size)};
    struct Restore {
        Impl& e;
        std::unique_ptr<History> old;
        ~Restore() {
            e.joint = nullptr;
            old->attempts = e.history.attempts;
            e.history = *old;
        }
    } restore{*this,std::make_unique<History>(history)};
    b.key ^= history.salt;
    history.reset();
    bool any = false;
    for (int j=0; j<=size; ++j) {
        const auto& pos = restore.old->nodes[j];
        Hand tag = pos.hand | LineProof::Tag;
        const auto& e = bounds.get(pos.key,tag);
        if (e.matches(pos.key,tag) && e.low>=group.claim(j)) {
            history.add(j,pos.key,pos.hand);
            any = true;
        }
    }
    if (!any) return false;
    joint = &group;
    return requires_prefix(b,36'000'000);
}

// A real capture of a block can add another piece on every lap. When
// only the king can move, try to prove all drops futile by comparing
// the available checks. A successful comparison is independent of the
// ceiling. Check the actual flights against that ceiling separately.
bool Solver::Impl::reduce_ray(const Board& b, int limit) {
    assert(!joint && !history.restricted() && rules!=Rules::Legal &&
           retraced.empty() && !frame_offset);
    MoveList moves;
    generate(b,Defend,moves);
    if (limit<ending(b) || std::none_of(moves.begin(),moves.end(),
                                       [](Move m) { return m.is_drop(); })) return false;
    for (Move m : moves) {
        if (m.is_drop()) continue;
        if (m.before!=King || m.capture) return false;
        bool fits = false;
        try_nodes(3'000'000,[&] {
            Board after = b;
            after.play(Defend,m);
            fits = can(after,Attack,limit-2,0);
        });
        if (!fits) return false;
    }
    struct Probes {
        Impl& e;
        void visit() { e.budget.visit(0); }
        bool minimum(Board b) { return e.can(b,Attack,score(1,true),0); }
        bool refuted(const Board& b) {
            auto v = e.raw_value(b,Defend);
            if (!v.solved()) v = e.scout(b,Defend,0,8'000'000,Inf);
            return v.nomate();
        }
    } probes{*this};
    return RayComparison(probes).all_futile(b);
}

// An attack that was optimal with the original hands may leave many
// expensive interpositions with the new hands. We only need ONE
// winning check here. Every alternative is tested against all replies.
Move Solver::Impl::closer_check(Board b, Move original, int limit) {
    Bits ray = table::between[b.king[Defend]][original.to()];
    if (!ray || original.capture || b.checkers(Defend)!=bit(original.to())) return {};
    b.undo(Attack,original);
    MoveList checks;
    generate(b,Attack,checks);
    for (Move m : checks) {
        if (m.from()!=original.from() || m.capture || m.after()!=original.after() ||
            !(ray & bit(m.to()))) continue;
        bool fits = false;
        try_nodes(100'000,[&] {
            Board near = b;
            near.play(Attack,m);
            fits = reduce_ray(near,limit) || can(near,Defend,limit,0);
        });
        if (fits) return m;
    }
    return {};
}

// Only an upper bound is needed on a shortcut. Replay the proposed
// checks with the new hands. At each defence prove the whole window
// from scratch or use a previously proved bound for this very state.
// The target can allow more plies than the suggested suffix contains.
bool Solver::Impl::shifted_upper(const Shift& hit, std::span<const Move> suffix) {
    Board b = hit.position;
    Side turn = Attack;
    for (Move m : suffix) {
        budget.visit(0,&b);
        auto& legal = frame(0).moves();
        generate(b,turn,legal);
        if (!legal.find(m.code)) return false;
        b.play(turn,m);
        turn = other(turn);
    }
    int n = int(suffix.size());
    if (turn!=Defend || !can(b,turn,hit.limit-score(n),0)) return false;
    Move replacement{};
    for (int i=n-1; i>=0; --i) {
        turn = other(turn);
        b.undo(turn,suffix[i]);
        Key k = position_key(b.key,turn);
        Hand h = b.hand[Attack];
        int high = hit.limit-score(i);
        if (turn==Defend) {
            assert(i>0 && i+1<n); // suffix starts and ends with a check
            auto prior = at_limit(k,h,turn,high,1,1);
            if (prior.mate()) continue;
            if (prior.nomate() || !reduce_ray(b,high)) {
                if (suffix[i].before==King && suffix[i+1].from()==suffix[i-1].to())
                    replacement = closer_check(b,suffix[i-1],high);
                // A successful replacement proves only the parent
                // attack. Store nothing for the original defence.
                if (!replacement && (prior.nomate() || !can(b,turn,high,0))) return false;
                continue;
            }
        }
        auto hint = turn==Attack ? (replacement ? replacement.code : suffix[i].code) : 0;
        replacement = {};
        store_limit(k,h,high,Value::win(0,high+1,hint),65535);
    }
    return true;
}

// A dropped block may give the attacker a piece normally collected
// much later on the board. Try skipping the trip to fetch that man.
// The future diagram is only a source of moves: the extra defending
// man may still attack, interpose, or change a capture along the way.
bool Solver::Impl::capture_block_early(const Board& after, Move drop, int at, int limit,
                                       std::span<const Move> line) {
    assert(!joint && !history.restricted() && defence_at<0 && drop.is_drop());
    MoveList checks, replies, legal;
    generate(after,Attack,checks);
    for (Move x : checks) {
        if (x.to()!=drop.to()) continue;
        Board b = after;
        b.play(Attack,x);
        generate(b,Defend,replies);
        Move king = replies.find(line[at].code);
        if (!king) continue;
        b.play(Defend,king);
        for (Bits men = b.side[Defend]; men;) {
            int sq = pop(men);
            if (raw(b.at(sq))!=drop.before) continue;
            Key key = b.key ^ table::zobrist[b.cell[sq]][sq];
            int j = history.find(position_key(key,Attack),b.hand[Attack],int(line.size())-1);
            if (j<=at+3) continue;
            std::vector<Move> plan{x,king};
            Board pos = b;
            for (int i=j; i<int(line.size()); ++i) {
                budget.visit(0,&pos);
                Side turn = Side((i-j)&1);
                generate(pos,turn,legal);
                Move m = legal.find(line[i].code);
                if (!m) break;
                plan.push_back(m);
                pos.play(turn,m);
            }
            if (plan.size()!=line.size()-j+2) continue;
            SideLine local(*this);
            if (shifted_upper({at+1,after,0,limit},plan)) return true;
        }
    }
    return false;
}

// A drop can send the same checking piece around a circuit while
// the king takes a step and returns. The six moves only give us an
// order to test. Rebuild the actual continuation with the extra man.
Solver::Impl::PawnCircuit Solver::Impl::pawn_circuit(Board b, std::span<const Move> line) {
    const Move flight = line.front();
    if (flight.before!=King || flight.capture || !number(b.hand[Defend],Pawn)) return {};
    const Bits checkers = b.checkers(Defend);
    if (!checkers || many(checkers)) return {};
    const int origin = first(checkers);
    const int piece = b.at(origin);
    if (piece!=Horse && piece!=Dragon) return {};
    MoveList replies;
    b.generate(Defend,replies);
    auto follow = [](Board& pos, Side side, Move m) {
        MoveList legal;
        pos.generate(side,legal);
        auto actual = legal.find(m.code);
        if (!actual) return false;
        pos.play(side,actual);
        return true;
    };
    for (Move d : replies) {
        if (!d.is_drop() || d.before!=Pawn) continue;
        Board first_pair = b;
        first_pair.play(Defend,d);
        const Move take(origin,d.to(),piece,Pawn);
        if (!follow(first_pair,Attack,take) || !follow(first_pair,Defend,flight)) continue;
        MoveList checks;
        first_pair.generate(Attack,checks);
        for (Move x : checks) {
            if (x.from()!=d.to() || x.capture) continue;
            Board q = first_pair;
            q.play(Attack,x);
            const Move back(flight.to(),flight.from(),King,0);
            const Move restore(x.to(),origin,piece,0);
            if (!follow(q,Defend,back) || !follow(q,Attack,restore)) continue;
            Board neutral = q;
            neutral.give_back(Pawn);
            if (!same_position(b,neutral)) continue;
            PawnCircuit r{d,{take,flight,x,back,restore}};
            Side side = Defend;
            for (Move m : line) {
                if (!follow(q,side,m)) return {};
                r.guide.push_back(m);
                side = other(side);
            }
            return r;
        }
    }
    return {};
}

// A side line may transpose to the verified suffix except for an
// extra attacking piece. Recheck the suffix with those hands, outside
// all active window frames. Its moves may be illegal or suboptimal.
// Keep only independently proved intervals. Always retry the original
// question about *all* defences, even on a successful replay.
bool Solver::Impl::check_defences(Board& b, int at, Move principal, int value, bool* shortcut,
                                  std::span<const Move> supplied, std::uint16_t* witness,
                                  std::span<const Loop> known) {
    // A real capture costs one ply after the drop, even if it could
    // have been free in the comparison at the parent. Test against
    // that larger threshold in the relaxed game with the real hand.
    // The same capture with the block returned to the defender cannot
    // be better for the attacker in this game.
    if (long_line && rules!=Rules::Legal && !replaying && !joint &&
        !history.restricted() && !history.watch && !checking_retraces && retraced.empty() &&
        at>=0 && at<int(supplied.size()) && value>=score(26) && value<score(96) &&
        !nonpawn_count(b.hand[Attack]) && number(b.hand[Attack],Pawn)>=2) {
        auto loop = pawn_circuit(b,supplied.subspan(at));
        if (loop.drop) {
            bool fits = false;
            Board probe = b;
            if (try_nodes(16'000'000,[&] { fits = can(probe,Defend,value,0,witness); }))
                return fits;
            Board root = b;
            root.play(Defend,loop.drop);
            const int target = value+3;
            const int horizon = (target-1)/4*2;
            auto resist = [&](int repeat_end, int last, std::uint64_t allowance) {
                assert(last<int(loop.guide.size()));
                auto trial = std::make_unique<Impl>(int(std::min<std::size_t>(
                    64,table.maximum*sizeof(Bucket)>>20)));
                trial->start(root,budget.limits,true,rules);
                TrialBudget charge(budget,trial->budget);
                trial->long_line = true;
                trial->supplied_length = int(loop.guide.size());
                Board pos = root;
                for (int i=0; i<=last; ++i) {
                    Side side = Side(i&1);
                    trial->history.add(i,position_key(pos.key,side),pos.hand[Attack]);
                    if (i<last) {
                        MoveList legal;
                        pos.generate(side,legal);
                        Move m = legal.find(loop.guide[i].code);
                        if (!m) return false;
                        loop.guide[i] = m; // undo must use the actual captured man
                        pos.play(side,m);
                    }
                }
                bool held = false;
                return trial->try_nodes(allowance,[&] {
                    held = !trial->prove_line_bounds(pos,last,loop.guide,target-score(last),
                                                     true,repeat_end);
                }) && held;
            };
            bool resists = resist(0,horizon,1'850'000'000);
            // Returning with another pawn can give the attacker a
            // shortcut on the supplied suffix. The defender may still
            // have the same block. Follow as many circuits as the hand
            // and horizon allow, then a few more checks to look beyond
            // the transition. Prove the whole interval independently,
            // including every departure and every zero-cost capture.
            const int laps = std::min(number(b.hand[Defend],Pawn),horizon/6);
            if (!resists && laps>1) {
                std::vector<Move> circuit{loop.drop};
                circuit.insert(circuit.end(),loop.guide.begin(),loop.guide.begin()+5);
                for (int j=1; j<laps; ++j)
                    loop.guide.insert(loop.guide.begin()+5,circuit.begin(),circuit.end());
                resists = resist(6*laps,std::min(horizon,6*laps+8),4'000'000'000ULL);
            }
            if (resists) {
                if (witness) *witness = loop.drop.code;
                return false;
            }
        }
    }
    // With a fixed prefix, try the supplied sequence as an upper
    // bound even before starting to group the lower bounds.
    bool prefix = history.prior && !supplied.empty() && rules!=Rules::Legal;
    if ((!long_line && !prefix) || (replaying && supplied.empty()) || value<score(96))
        return can(b,Defend,value,0,witness);
    assert(!joint && defence_at<0 && history.end<0);
    struct Reset {
        Impl& e;
        bool previous;
        ~Reset() { e.defence_at = -1; e.long_line = previous; }
    } reset{*this,long_line};
    long_line = true;
    defence_at = at;
    supplied_length = int(supplied.size());
    bool upper = false, interrupted = false;
    try {
        return refine_replies(b,principal,value,RefinementLevels,witness,known,supplied);
    } catch (const Shift& hit) {
        defence_at = -1;
        Result recovered;
        std::span<const Move> suffix;
        if (!supplied.empty()) {
            suffix = supplied.subspan(hit.index);
        } else {
            // Recover a minimax line with the OLD hands before changing
            // history. Only its moves are used in the new position.
            const auto& original = history.nodes[hit.index];
            Board previous = hit.position;
            assert(covers(previous.hand[Attack],original.hand));
            previous.hand[Defend] += previous.hand[Attack]-original.hand;
            previous.hand[Attack] = original.hand;
            exact_line(previous,Attack,hit.original,recovered);
            suffix = recovered.pv;
        }
        SideLine independent(*this);
        if (retraced.empty() &&
            !try_nodes(15'000'000,[&] { upper = shifted_upper(hit,suffix); }) &&
            !history.restricted() && !history.watch && rules!=Rules::Legal) {
            // A good ordering with the old hands can make a single
            // defence prohibitively expensive after a skipped sacrifice.
            // Recheck the proposed moves with small, empty tables. No
            // active frames survive a Shift. Reuse them and charge both
            // passes to the same clock and node limit.
            auto fresh = std::make_unique<Impl>(8);
            fresh->start(hit.position,budget.limits,true,rules);
            fresh->long_line = fresh->replaying = true;
            try_nodes(18'000'000,[&] {
                struct Restore {
                    Impl& parent;
                    Impl& child;
                    ~Restore() {
                        std::swap(parent.stack,child.stack);
                    }
                } restore{*this,*fresh};
                std::swap(stack,fresh->stack);
                TrialBudget charge(budget,fresh->budget);
                upper = fresh->shifted_upper(hit,suffix);
            });
            if (upper)
                store_limit(position_key(hit.position.key,Attack),hit.position.hand[Attack],
                            hit.limit,Value::win(0,hit.limit+1),65535);
        }
        if (!upper) {
            VerifyOptions opt;
            opt.optimal_only = true;
            opt.explain = false;
            opt.joint_after = 0;
            Verification trial;
            if (!supplied.empty() && retraced.empty()) {
                // This replay only seeds the table. Return to the actual
                // replies if it gets stuck on optimality in the new game.
                interrupted = !try_nodes(28'000'000,[&] {
                    verify_line(hit.position,suffix,opt,trial);
                });
            } else verify_line(hit.position,suffix,opt,trial);
        }
    }
    if (upper || interrupted) {
        // Repeat the full comparison, including neutral captures on
        // the original ray, without requesting the same replay again.
        defence_at = at;
        if (upper && shortcut) *shortcut = true;
        struct Restore {
            bool& flag;
            ~Restore() { flag = false; }
        } restore{trying_window};
        trying_window = true;
        if (interrupted)
            return refine_replies(b,principal,value,RefinementLevels,witness,known,supplied);
        return can(b,Defend,value,0,witness);
    }
    return can(b,Defend,value,0,witness);
}

// Find a short cooperative route. On a real branch route[0] has
// already been played. After a virtual capture the original reply
// may still be legal. Replay it first from the new diagram.
int Solver::Impl::reach_suffix(Board& pos, std::span<Move> route, int at, bool from_virtual) {
    int left = from_virtual ? 45'000 : 180'000;
    int end = 0;
    auto find = [&](auto&& self, int ply, int depth) -> bool {
        budget.visit(ply,&pos);
        --left;
        Side turn = ply&1 ? Attack : Defend;
        // The whole proposed route must be usable. Otherwise even one
        // forbidden intermediate position could invalidate the check
        // whose upper bound is saved on the way back.
        if (history.earlier(position_key(pos.key,turn),pos.hand[Attack])>=0) return false;
        if (ply) {
            int until = from_virtual ? at+depth : supplied_length;
            int j = history.find(position_key(pos.key,turn),pos.hand[Attack],until);
            if (j>=at+ply) {
                end = ply;
                return true;
            }
            if (!from_virtual && j>=0) return false;
        }
        if (ply==depth || !left) return false;
        auto& moves = frame(ply).moves();
        generate(pos,turn,moves);
        for (Move m : moves) {
            if (!ply && m!=route[0]) continue;
            route[ply] = m;
            pos.play(turn,m);
            if (self(self,ply+1,depth)) return true;
            pos.undo(turn,m);
            if (!left) break;
        }
        return false;
    };
    // Iterative deepening leaves pos at the first match.
    int step = from_virtual ? 2 : 1;
    for (int depth=step; left && depth<=int(route.size()); depth+=step)
        if (find(find,from_virtual ? 0 : 1,depth)) break;
    return end;
}

// A different flight or block may rejoin the verified suffix a few
// moves later. Prove its endpoint and every intervening defence. This
// also works when the original interval has been evicted from the table.
void Solver::Impl::follow_reply(Board pos, Move reply, int at, int target) {
    assert(!joint && defence_at<0 && history.end<0 && supplied_length>at);
    std::array<Move,10> route{reply};
    int end = reach_suffix(pos,route,at,false);
    if (!end || !can(pos,end&1 ? Attack : Defend,target-2*end,0)) return;
    for (int i=end-1; i>0; --i) {
        int high = target-2*i;
        Side turn = i&1 ? Attack : Defend;
        pos.undo(turn,route[i]);
        if (turn==Defend) {
            if (!can(pos,Defend,high,0)) return;
        } else {
            // One verified check establishes an upper bound. A lower
            // bound can also settle the price of a subsequent block.
            store_limit(position_key(pos.key,turn),pos.hand[Attack],high,
                        Value::win(0,high+1,route[i].code),65535);
            if (reply.is_drop()) can(pos,turn,high-1,0);
        }
    }
}

// When a near block is the principal reply, the same continuation
// often works against a farther one with the checker displaced. Prove
// upper bounds from the rejoin backwards. Test the attack after the
// principal reply in the opposite direction too: it can establish the
// price of the nearer block while comparing two virtual captures.
std::optional<bool> Solver::Impl::retry_blocks(const Board& b, Move principal, int target,
                                                std::uint16_t* witness, std::span<const Loop> known,
                                                std::span<const Move> supplied) {
    assert(defence_at>=0 && long_line && !joint && history.end<0);
    const int at = defence_at;
    struct Restore {
        Impl& e;
        int at;
        ~Restore() { e.defence_at = at; e.comparing_blocks = false; }
    } restore{*this,at};
    defence_at = -1;
    comparing_blocks = true;
    bool found = false;
    // A fixed prefix limits the reuse of lower bounds at the nearer
    // block. Give the independent test a longer trial.
    try_nodes(history.prior ? 55'000'000 : 8'200'000,[&] {
        MoveList replies, takes;
        window_moves(b,Defend,replies);
        Bits seen = bit(principal.to());
        for (Move drop : replies) {
            if (!drop.is_drop() || (seen & bit(drop.to()))) continue;
            seen |= bit(drop.to());
            Board after = b;
            after.play(Defend,drop);
            if (history.earlier(position_key(after.key,Attack),after.hand[Attack])>=0) continue;
            generate(after,Attack,takes);
            for (Move take : takes) {
                if (take.to()!=drop.to() || !(neutral_origins(b) & bit(take.from()))) continue;
                Board pos = after;
                pos.play(Attack,take);
                if (history.earlier(position_key(pos.key,Defend),pos.hand[Attack])>=0) continue;
                pos.give_back(drop.before);
                Bits check = pos.checkers(Defend);
                if (!(check & bit(take.to())) && !many(check)) continue;
                if (at_limit(position_key(pos.key,Defend),pos.hand[Attack],Defend,target,1,1).solved())
                    continue;
                Board start = pos;
                std::array<Move,8> route{principal};
                int end = reach_suffix(pos,route,at,true);
                if (!end || !can(pos,end&1 ? Attack : Defend,target-score(end),0)) continue;
                if (!known.empty() && !history.prior)
                    try_later_block(start,std::span(route).first(end),at,target,known,supplied);
                for (int i=end-1; i>=0; --i) {
                    Side side = i&1 ? Attack : Defend;
                    pos.undo(side,route[i]);
                    int high = target-score(i);
                    if (side==Attack) {
                        store_limit(position_key(pos.key,Attack),pos.hand[Attack],high,
                                    Value::win(0,high+1,route[i].code),65535);
                        if (i==1) can(pos,Attack,high-1,0);
                    } else if (!can(pos,Defend,high,0)) break;
                    if (!i) found = true;
                }
            }
        }
    });
    defence_at = at;
    if (found) {
        bool fits;
        if (try_nodes(3'400'000,[&] {
            Board copy = b;
            fits = can(copy,Defend,target,0,witness);
        })) return fits;
    }
    return {};
}

// A check played early can appear to save a pair of moves on the way
// to a later circuit. At its entrance the board or hands have changed,
// and a previously discounted block can now be a real resistance.
// Insert that reply and its capture, then try closing a lower bound on
// the entire variation. No exemption or score is copied from the lap.
void Solver::Impl::try_later_block(const Board& start, std::span<const Move> route, int at,
                                    int target, std::span<const Loop> known,
                                    std::span<const Move> supplied) {
    if (supplied.empty() || route.size()<2) return;
    // The first reply is a proposal, possibly itself a futile block.
    // Prove a bound starting at the attack immediately after it.
    const int required = target-2;
    const int last = (required-1)/4*2;
    if (last<=0 || last>=MaxPly-1) return;
    std::vector<Move> line;
    MoveList moves;
    auto attempt = [&](const Loop& loop, int gap, int changed, Move early) {
        line.clear();
        Board pos = start;
        auto play = [&](Move hint, bool displaced = false) {
            if (line.size()>=MaxPly) return false;
            budget.visit(0,&pos);
            Side side = line.size()%2 ? Attack : Defend;
            pos.generate(side,moves);
            Move m = moves.find(hint.code);
            if (!m && displaced && !hint.is_drop()) {
                // The same checking piece (or king) may be one square
                // away from its location on the original line.
                for (Move x : moves)
                    if (!x.is_drop() && x.before==hint.before && x.to()==hint.to() &&
                        x.promotes()==hint.promotes()) { m = x; break; }
            }
            if (!m) return false;
            pos.play(side,m);
            line.push_back(m);
            return true;
        };
        for (int j=0; j<gap; ++j) {
            Move m = j<int(route.size()) ? route[j] : supplied[at+j];
            if (!play(j==changed ? early : m,j>changed)) return false;
        }
        if (!play(loop.drop) || !play(loop.capture)) return false;
        bool skipped = false;
        for (int i=0; i<int(loop.line.size()); ++i) {
            if (play(loop.line[i],true)) continue;
            if (skipped || i+2>=int(loop.line.size()) || !play(loop.line[i+2],true)) return false;
            skipped = true;
            i += 2;
        }
        if (!skipped || !number(pos.hand[Attack],loop.drop.before)) return false;
        Board returned = pos;
        returned.give_back(loop.drop.before);
        if (!same_position(returned,loop.checked_position())) return false;
        // Continue with the real captured piece. Recheck every move,
        // since the defender may no longer have enough material.
        for (int i=at+gap; int(line.size())<=last+1 && i<int(supplied.size()); ++i)
            if (!play(supplied[i])) return false;
        if (int(line.size())<=last+1) return false;
        SideLine local(*this);
        pos = start;
        pos.play(Defend,line.front());
        auto attacks = std::span(line).subspan(1);
        for (int i=0; i<=last; ++i) {
            Side side = Side(i&1);
            history.add(i,position_key(pos.key,side),pos.hand[Attack]);
            if (i<last) pos.play(side,attacks[i]);
        }
        return prove_line_bounds(pos,last,attacks,required-score(last),true)==0;
    };
    for (const auto& loop : known) {
        int gap = loop.ply-1-at;
        if (!loop.via.empty() || gap<int(route.size()) || gap>32 ||
            at+gap>=int(supplied.size()) || gap+loop.line.size()>=MaxPly-2) continue;
        for (int i=1; i<int(route.size()); i+=2) {
            int end = std::min(at+gap+32,int(supplied.size()));
            for (int j=at+gap+1; j<end; j+=2) {
                if (route[i]!=supplied[j] && attempt(loop,gap,i,supplied[j])) return;
            }
        }
    }
}

// A zero-cost pair changes the board but not the score threshold. In
// this game a capture is an alternative to the real two-ply reply, so
// a disproof must account for every allowed capture. Propagate threshold
// estimates to let competing checks make progress between attempts.
Value Solver::Impl::free_capture(Board& b, Move block, int limit, int ply, PN p, PN d, int base,
                                  bool& shared) {
    shared = block.is_drop();
    if (limit<ending(b)) return LineProof::tentative(limit);
    if (ply+2>=MaxPly) throw Stop{"depth"};
    const bool mate_only = first_block_only(b,block);
    int checker = first(b.checkers(Defend));
    b.play(Defend,block);
    auto& takes = frame(ply+1).moves();
    generate(b,Attack,takes);
    Value loss = Value::lose(0);
    loss.len = std::uint16_t(limit+2);
    for (Move x : takes) {
        if (x.to()!=block.to() || (x.from()!=checker && rules!=Rules::Thematic)) continue;
        b.play(Attack,x);
        if (block.is_drop()) b.give_back(block.before);
        Bits ch = b.checkers(Defend);
        bool direct = (ch & bit(x.to())) != 0;
        bool different = !block.is_drop() && x.from()!=checker;
        if (different || direct || (block.is_drop() && many(ch))) {
            int target = (different || mate_only) ? ending(b) : limit;
            auto v = at_limit(position_key(b.key,Defend),b.hand[Attack],Defend,target,1,1);
            if (!v.solved()) v = bounded<Defend>(b,target,ply+2,p,d,base);
            if (v.nomate()) loss.depend(v);
            else loss = v;
        }
        if (block.is_drop()) {
            b.reclaim(block.before);
            if (!mate_only && loss.nomate() && direct && limit>=score(4,true) &&
                recapturable(b,checker,x)) {
                // A short king recapture needs at least one other
                // flight and no other kind of response. The checker
                // is adjacent, so these conditions cannot depend on
                // the hands. The relaxation remains monotone.
                auto& replies = frame(ply+2).moves();
                generate(b,Defend,replies);
                if (replies.size>=2 && std::all_of(replies.begin(),replies.end(),
                                                   [](Move m) { return m.before==King; })) {
                    auto v = at_limit(position_key(b.key,Defend),b.hand[Attack],Defend,limit,1,1);
                    if (!v.solved()) v = bounded<Defend>(b,limit,ply+2,p,d,base);
                    if (v.mate()) {
                        // The short recapture is the only variation
                        // allowed to need the block. In every other
                        // flight the attacker must still mate after
                        // returning it. The previous descent may have
                        // overwritten the list in frame(ply+2).
                        b.give_back(block.before);
                        generate(b,Defend,replies);
                        for (Move flight : replies) {
                            if (flight.to()==x.to()) continue;
                            b.play(Defend,flight);
                            auto trial = at_limit(position_key(b.key,Attack),b.hand[Attack],
                                                  Attack,limit-2,1,1);
                            if (!trial.solved())
                                trial = bounded<Attack>(b,limit-2,ply+3,p,d,base);
                            b.undo(Defend,flight);
                            if (!trial.mate()) { v = trial; break; }
                        }
                        b.reclaim(block.before);
                    }
                    if (v.nomate()) loss.depend(v);
                    else {
                        loss = v;
                        shared = false;
                    }
                }
            }
        }
        b.undo(Attack,x);
        if (!loss.nomate()) break;
    }
    b.undo(Defend,block);
    return loss;
}

}  // namespace tsume
