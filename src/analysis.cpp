#include "proof_numbers.hpp"
#include "route.hpp"

namespace tsume {
using namespace search;

namespace {
// Sliding interpositions are consecutive at the end of an evasion list.
// Only reorder within each class, never move a drop in front of a flight.
void prefer_move(MoveList& moves, std::uint16_t preferred, bool defending) {
    if (!preferred) return;
    Move* first = moves.begin();
    for (auto p = first; p != moves.end(); ++p) {
        if (p->code == preferred) {
            std::iter_swap(defending && p->is_drop() ? first : moves.begin(),p);
            return;
        }
        if (defending && !p->is_drop()) first = p+1;
    }
}

// Flights, captures and ordinary board blocks give unconditional lower
// bounds. Settle these before testing exceptional board blocks, and only
// then process drops in order of increasing distance from the king.
int order_blocks(MoveList& list, const Board& b) {
    Move* p = list.begin();
    Move* regular = p;
    while (p < list.end() && !p->is_drop()) {
        if (!b.lone_interposition(*p)) std::iter_swap(regular++,p);
        ++p;
    }
    if (p == list.end()) return int(regular-list.begin());
    int king = b.king[Defend];
    for (Move* q=p+1; q < list.end(); ++q) {
        Move m = *q;
        int at = distance(king,m.to());
        auto i = q;
        while (i > p && distance(king,i[-1].to()) > at) {
            *i = i[-1];
            --i;
        }
        *i = m;
    }
    return int(regular-list.begin());
}

// In a joint lower bound the test of a block is independent of the
// earlier flights. If several moving pieces can cover a diagonal, try
// a distant pawn block with few possible captures before those moves.
// Leave the list in square order for the common free-capture test.
int distant_pawn(const Board& b, const MoveList& moves, int regular) {
    if (regular<2 || moves.size<regular+2 || nonpawn_count(b.hand[Attack]) ||
        number(b.hand[Attack],Pawn)<2) return -1;
    Bits checkers = b.checkers(Defend);
    if (!checkers || many(checkers) || b.at(first(checkers))!=Horse) return -1;
    if (std::count_if(moves.begin(),moves.begin()+regular,
                      [](Move d) { return d.interposes(); })<2) return -1;
    int answer = -1, least = 10;
    for (int i=regular; i<moves.size; ++i) {
        Move d = moves.moves[i];
        if (!d.is_drop() || d.before!=Pawn || distance(d.to(),b.king[Defend])<2) continue;
        int attackers = count(b.attackers(d.to(),Attack,b.occupied));
        if (attackers<least) {
            least = attackers;
            answer = i;
        }
    }
    return answer;
}

int round_limit(int limit, Side turn) {
    // Normalise to a possible last score. At an attacking node a terminal
    // ply count is odd. At a defending node it is even (possibly zero).
    int plies = (limit+1)/2;
    if ((plies&1) != (turn == Attack)) return score(plies-1);
    return limit;
}
}  // namespace

std::uint16_t Solver::Impl::hint(const Board& b, Side turn) {
    Key k = position_key(b.key,turn);
    auto& item = bounds.get(k,b.hand[Attack]);
    if (item.matches(k,b.hand[Attack]) && item.best) return item.best;
    return raw_value(b,turn).best;
}

// In the bounded search len stores the score bound plus one, including
// the possible -1 score of a terminal position with surplus.
namespace {
Value below(int value, std::uint16_t best = 0) {
    return Value::win(0,value+1,best);
}
Value above(int value, std::uint16_t best = 0) {
    Value r = Value::lose(0);
    r.best = best;
    r.len = std::uint16_t(value+1);
    return r;
}
int bound(Value v) { return int(v.len)-1; }
}

Value Solver::Impl::at_limit(Key key, Hand h, Side turn, int limit, PN pn, PN dn) {
    if (limit < (turn == Attack ? 1 : h ? -1 : 0))
        return above(turn == Attack ? 1 : h ? -1 : 0);
    if (history.verified && history.end>=0) {
        int suffix = history.suffix(key,h);
        if (suffix>=0) {
            int exact = score(suffix);
            return exact<=limit ? below(exact) : above(exact);
        }
    }
    if (joint) {
        // The easier game inherits real upper bounds, never real lower bounds.
        const auto& real = bounds.get(key,h);
        if (real.matches(key,h) && real.high<=limit) return below(real.high,real.best);
    }
    Hand tag = window_hand(h);
    const auto& e = bounds.get(key,tag);
    bool found = e.matches(key,tag);
    if (found) {
        if (e.high <= limit) return below(e.high,e.best);
        if (e.low > limit) return above(e.low,e.best);
        if (e.at == limit && e.pn && e.dn) {
            auto r = Value::estimate(e.pn,e.dn,h);
            r.best = e.best;
            return r;
        }
    }
    // A miss in the unrestricted table leaves only the window's hint.
    // Preserve the full probe for banned histories and repetitions.
    if (!history.restricted() && !path.possible(key) && !table.get(key).matches(key)) {
        auto v = Value::estimate(pn,dn,h);
        if (found) v.best = e.best;
        return v;
    }
    auto u = probe(key,h,0,pn,dn);
    if (u.nomate()) return above(Infinity,u.best);
    if (u.mate()) {
        auto high = score(u.len,h != u.hand);
        if (high <= limit) return below(high,u.best);
    }
    auto r = Value::estimate(pn,dn,h);
    r.best = found && e.best ? e.best : u.best;
    return r;
}

void Solver::Impl::store_limit(Key key, Hand h, int limit, const Value& v, std::uint64_t work) {
    h = window_hand(h);
    auto& e = bounds.get(key,h);
    auto effort = std::uint16_t(std::min<std::uint64_t>(65535,work));
    if (!e.matches(key,h)) {
        if (effort < e.effort/4) return;
        if (!e.effort) ++bounds.used;
        e = {key,h,-1,Infinity,0,effort,0,0,0,0};
    }
    e.effort = std::max(e.effort,effort);
    if (v.best) e.best = v.best;
    if (v.mate()) {
        assert(bound(v) <= limit);
        e.high = std::int16_t(std::min<int>(e.high,bound(v)));
    } else if (v.nomate()) {
        assert(bound(v) > limit);
        e.low = std::int16_t(std::max<int>(e.low,bound(v)));
    } else {
        e.at = std::int16_t(limit);
        e.pn = v.pn;
        e.dn = v.dn;
    }
    assert(e.low <= e.high);
}

// Ask whether the attacker can win at all without returning to the
// preceding attacking position. An ordinary legal proof is insufficient
// here: a virtual capture can change which hands are seen along the path.
// Give the attacker that extra option after every defensive drop.
bool Solver::Impl::requires_return(Board b, StateKey target, Value proof, int limit, int ply,
                                   bool early) {
    // Spend the extra search mostly on suspected cycles. Skip it when
    // the excess length is already accounted for without a return, or a
    // known suffix will settle the window. If a hint was evicted, keep
    // the option of testing for a return. Hints alone never prune a move.
    Board pos = b;
    Side turn = Defend;
    bool traced_return = false;
    auto& moves = frame(ply).moves();
    for (int left=proof.len-length(limit); left>0 && proof.mate() && proof.best; --left) {
        budget.visit(ply,&pos);
        pos.generate(turn,moves);
        Move m = moves.find(proof.best);
        if (!m) break;
        pos.play(turn,m);
        turn = other(turn);
        if (turn==Attack && pos.key==target.key && pos.hand[Attack]==target.hand) {
            traced_return = true;
            break;
        }
        Key k = position_key(pos.key,turn);
        const auto& e = bounds.get(k,pos.hand[Attack]);
        if (left==1 || (e.matches(k,pos.hand[Attack]) &&
                        e.low==e.high && e.high>0)) return false;
        proof = raw_value(pos,turn);
    }
    // Two competing checks can keep each other's proof thresholds low
    // for a long time. On the first visit, test a loop actually seen on
    // the proof path, even if neither check has become expensive yet.
    if (early && !traced_return) return false;
    struct Restore {
        History& h;
        ~Restore() { h.set(-1); }
    } restore{history};
    history.avoid(target);
    b.key ^= history.salt;
    ++budget.stats.return_tests;
    // A checking capture must also give back the captured material to
    // repeat the position. Spend less on that speculation if the proof
    // trail is incomplete. An exhausted scout never rules out the move.
    bool captured = b.hand[Attack]!=target.hand && covers(b.hand[Attack],target.hand);
    // An incomplete trail can be a strong signal in a long saw, but
    // repeated unsuccessful guesses otherwise dominate verification.
    // Give untraced guesses less time when fewer than one in four of
    // the previous probes have succeeded, allowing three initial trials.
    bool unreliable = budget.stats.return_tests-budget.origin.tests >
                      3 + 4*(budget.stats.return_cuts-budget.origin.cuts);
    int effort = long_line || early || (!traced_return && (captured || unreliable)) ? 50000 : 24000000;
    bool required = scout(b,Defend,ply,effort,Inf).nomate();
    budget.stats.return_cuts += required;
    return required;
}

// At a one-ply window a flight or capture refutes the check. A sliding
// check with only interpositions needs the full tsume test, even if the
// defender has no pieces in hand.
Value Solver::Impl::last_check(Board& b, const MoveList& checks, int limit, int ply) {
    for (Move m : checks) {
        if (m.is_drop() && m.before==Pawn) continue; // uchifuzume
        int value = score(1,b.hand_after(Attack,m)!=0);
        if (value>limit) continue;
        b.play(Attack,m);
        bool mate = !history.banned(position_key(b.key,Defend),b.hand[Attack]) &&
                    !b.has_evasion(rules==Rules::Legal,rules==Rules::Legal);
        if (mate && rules!=Rules::Legal) {
            Bits checkers = b.checkers(Defend);
            if (!many(checkers) && table::between[b.king[Defend]][first(checkers)])
                mate = can(b,Defend,value-2,ply+1);
        }
        b.undo(Attack,m);
        if (mate) return below(value,m.code);
    }
    return above(limit==1 ? score(1) : score(3,true));
}

// Try the usual proof first. If a single descent proves expensive,
// change the order of proof.
template<Side S>
std::optional<Value> Solver::Impl::try_window(Board b, int limit, int ply, PN p, PN d,
                                               StateKey parent) {
    assert(!trying_window);
    struct Reset {
        bool& flag;
        ~Reset() { flag = false; }
    } reset{trying_window};
    trying_window = true;
    std::optional<Value> result;
    // Leave room within the enclosing defence trial for a replay
    // with the changed hands. Generated lines have a smaller budget.
    int allowance = 3'000'000;
    if (defence_at>=0) {
        if (!supplied_length) allowance = 110'000;
        else if (retraced.empty()) allowance = 250'000;
    }
    try_nodes(allowance,[&] { result = bounded<S>(b,limit,ply,p,d,0,parent); });
    return result;
}

namespace {
// A capture often returns to a bare king with a smaller attacking hand.
// Near the last rank there is less space for a lance or knight check.
int flight_priority(Move m, Bits open) {
    if (m.before!=King) return m.capture ? 150 : 0;
    int t = m.to();
    return 3*count(table::step[King][t]&open) + 3*std::min(file(t),8-file(t)) +
           4*rank(t) + 15*(rank(t)==8) + (m.capture ? 10*(6+m.capture) : 0);
}

}  // namespace

// Try a few ordinary defences without creating a full window for
// every check. The defender must exhibit an escape against ALL of
// them. A failure of this test leaves the normal search unchanged.
Value Solver::Impl::six_ply(Board& b, int limit, int ply, const MoveList& replies, Bits open) {
    const bool lone_king = b.king[Attack]==None;
    struct Candidate { int priority; Move move; };
    Candidate choices[4]{};
    int n = 0;
    for (Move d : replies) {
        if (d.before!=King && !d.capture) continue;
        int priority = flight_priority(d,open);
        if (n==4 && priority<=choices[3].priority) continue;
        int i = std::min(n,3);
        while (i && priority>choices[i-1].priority) {
            choices[i] = choices[i-1];
            --i;
        }
        choices[i] = {priority,d};
        if (n<4) ++n;
    }
    auto& checks = frame(ply+1).moves();
    for (int i=0; i<n; ++i) {
        Move d = choices[i].move;
        Key k = position_key(b.key_after(Defend,d),Attack);
        Hand h = b.hand[Attack];
        const auto& saved = bounds.get(k,h);
        if (saved.matches(k,h)) {
            if (saved.low>limit-2) return above(limit+1,d.code);
            if (saved.high<=limit-2) continue;
        }
        auto start = budget.stats.nodes;
        b.play(Defend,d);
        budget.visit(ply+1,&b);
        ++budget.stats.bounded;
        b.generate(Attack,checks);
        if (lone_king) b.filter_five_checks(checks);
        bool holds = true;
        for (Move m : checks) {
            b.play(Attack,m);
            budget.visit(ply+2,&b);
            ++budget.stats.bounded;
            auto escape = b.four_ply_reply(limit==11,lone_king);
            b.undo(Attack,m);
            if (!escape) { holds = false; break; }
        }
        b.undo(Defend,d);
        if (holds) {
            store_limit(k,h,limit-2,above(limit-1),budget.stats.nodes-start);
            return above(limit+1,d.code);
        }
    }
    return Value::estimate(1,1,b.hand[Attack]);
}

int Solver::Impl::WideOrder::bonus(Board& b, Side side, Move m, int limit, bool regular) const {
    const int king = b.king[Defend];
    int value = 0;
    if (side==Attack) {
        if (limit>=score(5,true) && m.is_drop()) {
            // Try a guarded contact check before a long series of blocks.
            if (distance(m.to(),king)==1 && b.attackers(m.to(),Attack,b.occupied))
                value += 8;
            value += 3*(m.before<=Gold ? m.before : 2);
        }
    } else if (regular) {
        if (m.before!=King) value += 9;
        if (limit>=score(5,true)) {
            // Prefer a flight or capture with few checks left. The cheaper
            // mate-in-one and mate-in-three tests handle the last plies.
            MoveList checks;
            b.play(Defend,m);
            b.generate(Attack,checks);
            b.undo(Defend,m);
            value -= 5*checks.size;
        }
    }
    if (limit<=score(12)) {
        const auto& pair = killer[side][king];
        if (m.code==pair[0]) value += 9;
        else if (m.code==pair[1]) value += 4;
        const auto& f = frequency[side][king][m.to()];
        value += 15*(f.cuts+1)/(f.visits+12);
    }
    return value;
}

void Solver::Impl::WideOrder::update(int king, Side side, Move m, bool good) {
    auto& pair = killer[side][king];
    if (good && m.code!=pair[0]) {
        pair[1] = pair[0];
        pair[0] = m.code;
    }
    auto& f = frequency[side][king][m.to()];
    if (++f.visits>=512) {
        f.visits /= 2;
        f.cuts /= 2;
    }
    f.cuts += good;
}

// Null-window search. Ask whether the attacker can force a score <= limit.
// Proof numbers determine which of the undecided children to refine first.
// Only a rigorous upper or lower score bound survives a change of window.
template<Side S>
Value Solver::Impl::bounded(Board& b, int limit, int ply, PN thp, PN thd, int base,
                           StateKey parent) {
    constexpr bool attacking = S == Attack;
    constexpr auto them = other(S);
    auto start = budget.stats.nodes;
    budget.visit(ply,&b);
    ++budget.stats.bounded;
    if (((start-budget.origin.nodes) & 4095) == 0 && bounds.used > bounds.mask/2)
        bounds.grow();
    Key key = position_key(b.key,S);
    Hand h = b.hand[Attack];
    const int floor = attacking ? 1 : ending(b);
    // An interposition may begin with a zero-cost pair. Once at least
    // one real ply has also been charged, a violated lower bound here
    // would imply a strictly smaller counterexample in the interval.
    if (joint && !base && ply && history.top[key&8191] &&
        (joint->attacking() || limit+2<joint->claim(joint->at))) {
        auto cut = line_bound(key,h,limit);
        if (cut.nomate()) return cut;
    }
    // The king may have skipped a short detour to collect a sacrifice.
    // On an expensive exact diagram match with different hands, let the
    // outer verifier try replaying that suffix once from the bottom up.
    // A change of hands may remove a whole lap. Replaying a distant
    // suffix can then cost more than solving the reply directly.
    // Estimate the total length from the prefix and the current limit.
    const bool long_generated = !supplied_length && defence_at>=0 &&
                                limit+score(defence_at)>=score(1024);
    if (attacking && defence_at>=0 && !trying_window && !base && ply<=8 && limit>=score(96) &&
        !replaying && !history.prior) {
        int span = retraced.empty() && !long_generated ? 32 : 8;
        for (int i=history.top[key&8191]; i; i=history.nodes[i-1].prev) {
            int j = i-1;
            const auto& n = history.nodes[j];
            if (n.key!=key || n.hand==h || !covers(h,n.hand) || j<=defence_at+ply ||
                j>defence_at+ply+span) continue;
            int original = 0;
            if (supplied_length) {
                if (score(supplied_length-j)>limit) continue;
            } else {
                // The guide used for minimisation is only a legal path.
                // Its remaining length may include pointless sacrifices
                // or omit whole circuits. Require a solved position.
                const auto& known = bounds.get(key,n.hand);
                if (!known.matches(key,n.hand) || known.low!=known.high ||
                    known.low<1 || known.high>limit) continue;
                original = known.high;
            }
            if (auto v = try_window<S>(b,limit,ply,thp,thd,parent)) return *v;
            throw Shift{j,b,original,limit};
        }
    }
    // A check may win only by returning to an earlier part of the
    // chase. Ask that question before the ordinary proof search, even
    // if an unbounded proof via a return is already in the table. A
    // successful probe commits the group to prove the earlier claims.
    // During a restoration test an empty set of exemptions can also
    // mean that a candidate circuit is being proved independently.
    // Let these replays use their own line before probing for returns.
    const bool prefix_trial = joint && joint->attacking() && joint->last>=52 && !history.prior &&
                              ((!checking_retraces && retraced.empty()) ||
                               (!retraced.empty() && !replaying && joint->claim(joint->last)<score(96) &&
                                count(b.occupied)<32));
    bool tried_long = false;
    if (!attacking && prefix_trial && !trying_window && !base && ply==1 &&
        limit>=score(20) && key!=history.nodes[joint->at+1].key) {
        const Hand tag = window_hand(h);
        const auto& w = bounds.get(key,tag);
        if (!w.matches(key,tag) || w.at!=limit || std::min(thp,thd)>=1024) {
            // Some chases have a long forced prelude before the first
            // return. Spend more only after repeated successful probes,
            // while the attacker has at most pawns in hand.
            const auto hits = budget.stats.return_cuts-budget.origin.cuts;
            const auto probes = budget.stats.return_tests-budget.origin.tests;
            tried_long = hits>=8 && hits*2>=probes && !nonpawn_count(h);
            if (requires_prefix(b,tried_long ? 13'000'000 : 60'000))
                return LineProof::tentative(limit);
        }
    }
    // Try DFPN near the root of each window and at expensive subproblems.
    // A long proof only provides move ordering. A failed attempt supplies
    // neither a lower bound nor an upper bound on the score.
    // When the defender has lots of room to disprove a check, a few
    // plies of transposition can hide a cheap escape from the root scout.
    bool near_root = ply<=base+7 && thp>=8 && thd>=4096;
    // A quiet chase may go many plies before the first genuine escape.
    // In an attacker's window (odd distance to this defence) test such
    // escapes when much of the work is in the ply-limited search. Keep
    // reply windows cheap when proving that a whole line fits the cap.
    bool retry = !attacking && limit>=64 && ply>base+1;
    if (retry && !near_root) {
        // A rich attacking hand makes even medium-length windows wide.
        // Try to find an outright escape sooner in a joint disproof,
        // unless an early strategy switch already reordered the blocks.
        bool wide = joint && limit<score(96) && nonpawn_count(h)>=3;
        retry = ((ply-base)&1) && ply<=base+127 && thp>=4 && thd>=8 &&
                (budget.stats.bounded-budget.origin.bounded)*(wide ? 16 : 8)>=start-budget.origin.nodes;
    }
    if (retry) {
        const auto& e = bounds.get(key,h);
        if (e.effort==65535 && e.key==key && e.hand==h) retry = false;
    }
    // A long legal proof can shorten to a winning score in just a few
    // bounded visits. Give that search a head start before spending any
    // of the shared budget on a different check.
    const bool candidate = probe_nodes>0 && !base && ply==1 &&
                           budget.stats.bounded-budget.origin.bounded>=16'384;
    // On a supplied defence, read each reply's score first. A fresh
    // search of the whole position cannot see the repaired bounds.
    const bool compare_replies = !attacking && !ply && defence_at>=0 && supplied_length;
    if (!compare_replies && (!direct_window || candidate) && !short_chase(limit) &&
        (retry || ply <= base+1 || (thp >= 200 && thd >= 200))) {
        auto u = probe(key,h,0);
        // Raising a proof-number threshold can bring us back to the same
        // open window several times. Continue the bounded search on small
        // increases. Give a hard, isolated branch another chance to find
        // an escape when both thresholds are high.
        Hand tag = window_hand(h);
        const auto& old = bounds.get(key,tag);
        bool revisiting = std::min(thp,thd)<1024 && old.effort==65535 &&
                          old.key==key && old.hand==tag && old.at==limit && old.pn && old.dn;
        // Once a proof spans many attacks, an alternate check often
        // has a mate but only via a return to the line. Test that
        // dependence before looking for another unrestricted strategy.
        const bool wide = joint && joint->attacking() && joint->last-joint->first>=96 &&
                          limit>=score(80);
        if (!u.solved() && !revisiting && (retry || !u.best || ply <= base+1) &&
            !((wide || prefix_trial) && !ply)) {
            if (!attacking && wide && !tried_long && !trying_window && !base && ply==1 &&
                key!=history.nodes[joint->at+1].key && requires_prefix(b,12'000'000))
                return LineProof::tentative(limit);
            if constexpr (!attacking) {
                if (ply==1 && !base && !trying_window && rules!=Rules::Legal && long_line &&
                    history.end<0 && !candidate && limit>=score(96) && !replaying &&
                    defence_at<0 && !checking_retraces && retraced.empty() &&
                    (!joint || (joint->attacking() && key!=history.nodes[joint->at+1].key))) {
                    if (Move d = distant_escape(b,parent)) {
                        if (open_escapes.size()<128) open_escapes.push_back(b);
                        auto loss = Value::lose(h);
                        loss.best = d.code;
                        save(key,loss,0,1'000'000);
                        return above(Infinity,d.code);
                    }
                }
                if (ply==1 && !base && !trying_window && rules!=Rules::Legal && long_line &&
                    !history.watch && history.end<0 && !candidate &&
                    number(h,Pawn) && !nonpawn_count(h) && count(b.occupied)>=28 &&
                    limit>=score(26) && limit<=score(70)) {
                    if (number(h,Pawn)==1) {
                        if (Move d = pawn_escape(b,true)) {
                            if (open_escapes.size()<128) open_escapes.push_back(b);
                            auto loss = Value::lose(h);
                            loss.best = d.code;
                            save(key,loss,0,1'000'000);
                            return above(Infinity,d.code);
                        }
                    } else if (prefix_trial && !joint->requests.empty() && joint->at<joint->last &&
                               limit+1<=joint->claim(joint->at) &&
                               pawn_escape(b,true,&history.nodes[joint->at])) {
                        // A return with fewer pawns preserves this
                        // lower bound, but cannot exclude a longer mate.
                        return LineProof::tentative(limit);
                    }
                }
            }
            // A shallow failed check can often be ruled out for *all*
            // lengths. At a long window's root, spend more on finding
            // that escape before expanding the same checks at many depths.
            bool deep = ply <= base+1;
            // Give the extra budget only to a top-level candidate check.
            // Nested neutral captures and competing short lines need to
            // reach the exact window before spending that much on DFPN.
            int horizon = !attacking && !base && ply==1 ? limit/2 : 0;
            int effort = candidate ? probe_nodes : escape_effort(horizon,h);
            int retry_effort = long_line ? 14000 : near_root ? 200000 : 30000;
            const bool independent = refinement.plies && !joint && !history.restricted() &&
                                     !history.watch && !wide_window;
            // A hard check a few plies below the alternative can be
            // easier to refute once for all lengths. Share the extra
            // effort across the guide, never once per descendant.
            const int distance = ply-base;
            const bool extra = retry && independent && refinement.plies>64 &&
                               !replaying && !trying_window && refinement.extra_nodes>0 &&
                               distance>=3 && distance<=9 && (distance&1) && limit<=score(80) &&
                               !nonpawn_count(h) && std::min(thp,thd)>=8 && std::min(u.pn,u.dn)>=4;
            if (extra) retry_effort = refinement.extra_nodes;
            const auto before = budget.stats.nodes;
            auto proof = deep || retry ? scout(b,S,ply,deep ? effort : retry_effort,
                                               Inf,horizon)
                                       : scout(b,S,ply,50000,1024);
            if (extra) refinement.extra_nodes -= int(budget.stats.nodes-before);
            if (candidate) probe_nodes = std::max(0,probe_nodes-int(budget.stats.nodes-start));
            if (proof.nomate()) return above(Infinity,proof.best);
            if (proof.mate() && score(proof.len,proof.hand!=h) <= limit)
                return below(score(proof.len,proof.hand!=h),proof.best);
            u = proof;
        }
        if constexpr (!attacking) {
            if (joint && !trying_window && joint->attacking() && !base && ply==1 &&
                u.mate() && limit>=score(80) && key!=history.nodes[joint->at+1].key &&
                (!old.matches(key,tag) || old.at!=limit || std::min(thp,thd)>=8)) {
                if (auto v = try_window<S>(b,limit,ply,thp,thd,parent)) return *v;
                if (requires_prefix(b)) return LineProof::tentative(limit);
            }
            // A shortest solution cannot spend positive plies returning
            // to its own start. This refutation is valid only in the
            // caller's OR node, never as an independent bound here.
            if (ply==base+1 && !history.restricted() && u.mate() && limit>=32 &&
                score(u.len)>limit+4) {
                bool early = std::min(thp,thd)<1024;
                if ((!early || !old.matches(key,tag) || old.at!=limit) &&
                    requires_return(b,parent,u,limit,ply,early))
                    return above(limit+1);
            }
        }
    }
    // Every real ply spends two units of the score. A shortest proof
    // cannot require revisiting this ancestor. A nested comparison of
    // a virtual capture has its own base and must not see the outer path.
    WindowPath::Step step(window_path,key,h,ply);
    // A change of hands can evade an exact ban in the fixed prefix.
    if (int earlier = step.repeat(base,joint && !history.prior); earlier>=0) {
        auto loss = above(limit+1);
        loss.lo = loss.hi = std::uint16_t(earlier);
        return loss;
    }
    // A king flight or capture cannot be discounted as a block. The
    // three- and four-ply tests also handle counterchecks. Only the
    // two-flight filter assumes a lone king. Avoid excluded moves and
    // any window that needs to track or reconsider the supplied line.
    const bool simple = !joint && !history.restricted() && retraced.empty() &&
                        !history.watch && !checking_retraces;
    const bool short_test = limit>=5 && limit<=8 && simple &&
                            (wide_window || (!supplied_length && !long_line));
    const bool sparse = limit>=9 && limit<=12 && simple && !wide_window &&
                        !supplied_length && !long_line &&
                        count(b.occupied)<=16 && count(b.side[Attack])<=8;
    if (!attacking && short_test && limit>=7) {
        if (Move d = b.four_ply_reply(limit==7)) {
            auto loss = above(limit+1,d.code);
            store_limit(key,h,limit,loss,budget.stats.nodes-start);
            return loss;
        }
    }
    Frame& f = frame(ply);
    auto& moves = f.moves();
    if (!attacking && sparse && limit>=11 && ply+2<MaxPly) {
        moves.size = 0;
        Bits open = ~(b.evasions(moves) | b.side[Defend]);
        Value v = six_ply(b,limit,ply,moves,open);
        if (v.nomate()) {
            store_limit(key,h,limit,v,budget.stats.nodes-start);
            return v;
        }
    } else window_moves(b,S,moves,ply);
    bool short_cut = false;
    if (attacking && short_test && limit<=6) {
        int before = moves.size;
        b.filter_three_checks(moves,limit==5);
        short_cut = moves.size<before;
    }
    if (attacking && sparse && b.king[Attack]==None && limit<=10) {
        int before = moves.size;
        b.filter_five_checks(moves);
        short_cut = moves.size<before;
    }
    const int n = moves.size;
    int regular = n, first_block = -1;
    auto* items = f.children(n);
    const bool prefetch = n>=4;
    int base_low = floor;
    bool looked_up_base = false;
    int failed_neutral = None;
    int tried_neutral = None;
    const auto preferred = attacking && limit<=2 ? 0 : hint(b,S);
    Value r;
    if (!n) {
        r = attacking ? above(short_cut ? limit+1 : Infinity) : below(floor);
        goto done;
    }
    if constexpr (attacking) {
        if (limit <= 2) {
            b.filter_mate_checks(moves);
            r = last_check(b,moves,limit,ply);
            goto done;
        }
        if (n > 1) {
            if (Move m = b.mate_one(moves);
                m && (!history.restricted() ||
                      !history.banned(position_key(b.key_after(Attack,m),Defend),b.hand_after(Attack,m)))) {
                r = below(score(1,b.hand_after(Attack,m)!=0),m.code);
                goto done;
            }
        }
    } else {
        // At most one more check. A single flight often refutes the
        // window. Test it before sorting blocks and looking up all
        // siblings. King moves are first and can never be futile.
        if (!joint && !checking_retraces && limit>=3 && limit<=4 && moves.moves[0].before==King) {
            Move flight = moves.moves[0];
            for (Move m : moves) {
                if (m.before!=King) break;
                if (m.code==preferred) { flight = m; break; }
                if (m.capture && !flight.capture) flight = m;
            }
            Key k = position_key(b.key_after(Defend,flight),Attack);
            auto child = at_limit(k,h,Attack,limit-2,1,1);
            if (!child.solved()) {
                b.play(Defend,flight);
                child = bounded<Attack>(b,limit-2,ply+1,Inf,Inf,base,{key,h});
                b.undo(Defend,flight);
            }
            if (child.nomate()) {
                r = above(std::min(Infinity,bound(child)+2),flight.code);
                r.depend(child);
                goto done;
            }
            if (child.mate() && n==1) {
                r = below(bound(child)+2,flight.code);
                goto done;
            }
        }
        if (rules != Rules::Legal) regular = order_blocks(moves,b);
        if (joint && joint->full<=score(96) && !base && ply<=7 &&
            limit>=score(18) && limit<=score(86))
            first_block = distant_pawn(b,moves,regular);
        if (regular) base_low = 3;
        if (limit < 3 && regular) {
            r = above(3,moves.moves[0].code);
            goto done;
        }
    }
    // Overlap reads from both tables in wide nodes. For a short move list
    // the cost of a second pass is rarely recovered.
    if (prefetch) for (int i=0; i<n; ++i) {
        Move m = moves.moves[i];
        Key k = child_keys[i] = position_key(b.key_after(S,m),them);
        Hand child = attacking ? b.hand_after(S,m) : h;
        __builtin_prefetch(&bounds.data[Bounds::index(k,window_hand(child))&bounds.mask],0,1);
        __builtin_prefetch(&table.get(k),0,1);
    }
    for (int i = 0; i < n; ++i) {
        Move m = moves.moves[i];
        Key k = prefetch ? child_keys[i] : position_key(b.key_after(S,m),them);
        Hand new_h = attacking ? b.hand_after(S,m) : h;
        int dist = distance(m.to(),b.king[Defend]);
        int order = (m.code == preferred ? 200 : 0) + (m.capture ? 20 : 0)
                    + (attacking ? (m.promotes() ? 4 : 0)-dist : (m.before == King ? 8 : 0));
        PN initial = attacking && m.after()!=Knight ? std::max(1,dist) : 1;
        auto child = at_limit(k,new_h,them,limit-2,initial,1);
        if (wide_window && !child.solved())
            order += wide_window->bonus(b,S,m,limit,i<regular);
        items[i] = {m,child,order};
        if constexpr (attacking) {
            if (child.mate()) { r = below(bound(child)+2,m.code); goto done; }
        } else {
            if (child.nomate() && (i<regular || bound(child)==Infinity)) {
                r = above(std::min(Infinity,bound(child)+2),m.code);
                goto done;
            }
        }
    }
    // A distant block may give away an immediate mating attack. A short
    // legal proof can save a very long neutral comparison. Finish reading
    // all prefetched keys first: scout() reuses the child_keys buffer.
    if (!attacking && long_line && !joint && ply==base && limit>=score(32)) {
        for (int i=regular; i<n; ++i) {
            auto& item = items[i];
            if (!item.move.is_drop() || item.val.solved()) continue;
            Board after = b;
            after.play(Defend,item.move);
            auto v = raw_value(after,Attack);
            if (!v.solved()) v = scout(after,Attack,ply+1,5000,Inf);
            if (v.mate() && score(v.len,v.hand!=h)<=limit-2)
                item.val = below(score(v.len,v.hand!=h),v.best);
            if (v.nomate()) { r = above(Infinity,item.move.code); goto done; }
        }
    }
    for (;;) {
        PN best = Inf, second = Inf, largest = 0, active = 0;
        std::uint64_t sum = 0;
        int choice = -1, priority = -100000;
        PN progress = 0;
        // A removed check was only refuted at this limit. It might be
        // better than every check remaining in the list at a longer one.
        int witness = attacking ? (short_cut ? limit+1 : Infinity) : floor;
        std::uint16_t witness_move = 0;
        for (int index = 0; index < n; ++index) {
            int i = index;
            if constexpr (!attacking) {
                if (index<=first_block) i = index ? index-1 : first_block;
            }
            auto& item = items[i];
            PN p = attacking ? item.val.pn : item.val.dn;
            PN d = attacking ? item.val.dn : item.val.pn;
            if (!d) {
                if (item.order == -9999) continue;
                int val = std::min(Infinity,bound(item.val)+2);
                if (attacking ? val < witness : val > witness) {
                    witness = val;
                    witness_move = item.move.code;
                }
                continue;
            }
            if constexpr (!attacking) {
                if (joint && i>=regular) {
                    if (active) break;
                    // In the auxiliary game an interposition can exceed
                    // the window only if both real and free replies fail.
                    if (!p) {
                        Move m = item.move;
                        bool shared;
                        auto v = free_capture(b,m,limit,ply,thp,thd,base,shared);
                        if (v.nomate()) {
                            r = above(limit+1,m.code);
                            r.depend(item.val);
                            r.depend(v);
                            goto done;
                        }
                        if (!v.mate()) {
                            r = v;
                            r.best = m.code;
                            goto done;
                        }
                        for (int j=i; j<n; ++j) {
                            if (j!=i && (!shared || items[j].move.to()!=m.to())) break;
                            items[j].val = below(-1);
                            items[j].order = -9999;
                        }
                        continue;
                    }
                } else if (i>=regular && !item.move.is_drop()) {
                    // Check an exceptional moving interposition only if
                    // the real pair would exceed the current window.
                    if (active) break;
                    if (!p) {
                        if (board_block_futile(b,item.move,witness,ply)) {
                            item.val = below(-1);
                            item.order = -9999;
                            continue;
                        }
                        r = above(std::min(Infinity,bound(item.val)+2),item.move.code);
                        r.depend(item.val);
                        goto done;
                    }
                } else if (i>=regular) {
                    if (active) break;
                    if (rules != Rules::Legal && !looked_up_base && limit > 3) {
                        // Every ordinary reply has now been proved within
                        // the window. One of them may also have a matching
                        // lower bound from the already verified suffix.
                        looked_up_base = true;
                        for (int j=0; j<regular; ++j) {
                            Key k = position_key(b.key_after(Defend,items[j].move),Attack);
                            const auto& e = bounds.get(k,h);
                            if (e.matches(k,h) && e.low+2==limit) {
                                base_low = limit;
                                break;
                            }
                        }
                    }
                    Move drop = item.move;
                    // An exact score for a nearer drop can survive in
                    // the table even outside a comparison of two lines.
                    // It is only a hint. Recheck all the earlier replies
                    // for effectiveness, excluding the current square.
                    if (!ply && i>regular && base_low<limit && witness==limit &&
                        tried_neutral!=drop.to() &&
                        ((defence_at>=0 && supplied_length) || comparing_blocks ||
                         (limit>=score(20) && ((!long_line && !direct_window) || limit<=score(120)) &&
                          !joint && !wide_window && !history.restricted() &&
                          !history.watch && retraced.empty()))) {
                        tried_neutral = drop.to();
                        for (int j=regular; j<i; ++j) {
                            Move m = items[j].move;
                            if (!m.is_drop() || m.to()==drop.to() || items[j].order==-9999) continue;
                            Key k = position_key(b.key_after(Defend,m),Attack);
                            const auto& e = bounds.get(k,h);
                            if (!e.matches(k,h) || e.low+2!=limit) continue;
                            if (!prior_within(b,moves,drop.to(),limit-1,ply)) base_low = limit;
                            break;
                        }
                    }
                    // With B known exactly, try the shared neutral capture
                    // before any of the different real captures. If it
                    // fails, all pieces on this square must be taken seriously.
                    bool ignore = false;
                    // A second interposition may transpose to an already
                    // analysed virtual capture, including at the root of
                    // a comparison of two placements on a verified line.
                    // Check that an ordinary defence actually attains B.
                    bool placement = !ply && comparing_blocks && direct_window;
                    bool continuation = !ply && (history.verified || placement) && history.end<0 &&
                                        !joint && !long_line;
                    if (rules!=Rules::Legal && p && ply==base && (ply>0 || continuation) && limit>=64 &&
                        regular && witness==limit && base_low<limit && tried_neutral!=drop.to()) {
                        tried_neutral = drop.to();
                        if (neutral(b,drop,limit,ply)) {
                            for (int j=0; j<regular; ++j) {
                                if (bound(items[j].val)+2 < limit) continue;
                                Move m = items[j].move;
                                b.play(Defend,m);
                                bool shorter = can(b,Attack,limit-3,ply+1);
                                b.undo(Defend,m);
                                if (!shorter) {
                                    base_low = limit;
                                    ignore = true;
                                    break;
                                }
                            }
                        }
                    }
                    // At long horizons a piece gained from a real drop
                    // often mates quickly while the neutral capture starts
                    // the entire chase again. Delay that comparison until
                    // the actual drop has exceeded the window.
                    if (rules != Rules::Legal && base_low==limit && limit>3 &&
                        (!p || (long_line && ply==base) || continuation || limit<score(128))) {
                        if (!ignore && failed_neutral!=drop.to()) {
                            // At a long horizon a fresh neutral search
                            // may repeat all the remaining laps. Look
                            // for a cached rejoin first and defer the
                            // full comparison until the real reply
                            // exceeds the window.
                            bool defer = long_line && limit>=score(256) &&
                                         (defence_at<0 || long_generated);
                            bool cached = p && (placement || defer);
                            ignore = neutral(b,drop,limit,ply,nullptr,cached);
                            if (!ignore && !cached) failed_neutral = drop.to();
                        }
                    } else if (!p) {
                        // Every earlier defence already fits the window.
                        // Their largest proved upper bound also bounds B,
                        // even if it includes a drop on this very square.
                        assert(base_low <= witness && witness <= limit);
                        ignore = blocks_are_futile(b,moves,drop,base_low,witness,ply);
                    }
                    if (ignore) {
                        // Remove all piece types at this destination.
                        for (int j = i; j < n; ++j) {
                            if (items[j].move.to() == drop.to()) {
                                items[j].val = below(-1);
                                items[j].order = -9999;
                            }
                        }
                        continue;
                    }
                    if (!p && short_recapture(b,moves,drop,base_low,witness,limit,ply)) {
                        // Only this piece type has been tested with the
                        // extra material in the short variation.
                        item.val = below(-1);
                        item.order = -9999;
                        continue;
                    }
                    if (!p) {
                        r = above(std::min(Infinity,bound(item.val)+2),drop.code);
                        r.depend(item.val);
                        goto done;
                    }
                }
            }
            ++active;
            if (!wide_window) {
                // Use the piecewise linear estimate from the long proof pass.
                // A single open child costs its full d. For multiple
                // children only the largest residual is charged once.
                const PN cost = linear_cost<S>(d,p);
                largest = std::max(largest,d-cost);
                sum += cost;
            } else {
                largest = std::max(largest,d);
                if constexpr (!attacking) sum += d;
            }
            if (p < best || (p == best && (item.order > priority ||
                (item.order == priority && d > progress)))) {
                progress = d;
                second = best;
                best = p;
                priority = item.order;
                choice = i;
            } else second = std::min(p,second);
            if (!attacking && i>=regular) break;
        }
        if (!active) {
            r = attacking ? above(witness,witness_move) : below(witness,witness_move);
            if constexpr (attacking)
                for (int i=0; i<n; ++i) r.depend(items[i].val);
            break;
        }
        // The private short-window pilot charges distinct replies in
        // full and uses max plus the remaining move count at OR nodes.
        const auto extra = !wide_window ? sum :
            (attacking ? std::uint64_t(active-1) : sum-largest);
        PN combined = PN(std::min<std::uint64_t>(Inf-1,largest+extra));
        PN pn = attacking ? best : combined, dn = attacking ? combined : best;
        if (pn >= thp || dn >= thd) {
            r = Value::estimate(pn,dn,h);
            r.best = items[choice].move.code;
            break;
        }
        assert(choice >= 0);
        PN delta = wide_window ? second/10 : second>>2;
        PN min_threshold = std::min(attacking ? thp : thd,second+delta+1);
        PN max_threshold = attacking ? thd : thp;
        if (!wide_window)
            max_threshold = linear_bound<S>(max_threshold,combined,largest,progress,best);
        else if (max_threshold!=Inf)
            max_threshold -= PN(extra);
        // Resolve a cheap child in one null-window search. Repeated
        // threshold increases cost more than the last few plies here.
        if (limit<=score(wide_window ? 8 : 5)) min_threshold = max_threshold = Inf;
        auto& item = items[choice];
        auto trial = !ply ? budget.trial(b,item.move) : Budget::TrialMove{nullptr};
        b.play(S,item.move);
        item.val = bounded<them>(b,limit-2,ply+1,attacking ? min_threshold : max_threshold,
                                 attacking ? max_threshold : min_threshold,base,{key,h});
        b.undo(S,item.move);
        if (wide_window && limit<=score(12) && item.val.solved())
            wide_window->update(b.king[Defend],S,item.move,
                                attacking ? item.val.mate() : item.val.nomate());
        if constexpr (attacking) {
            if (item.val.mate()) { r = below(bound(item.val)+2,item.move.code); break; }
        } else {
            if (item.val.nomate() && (choice<regular || bound(item.val)==Infinity)) {
                r = above(std::min(Infinity,bound(item.val)+2),item.move.code);
                r.depend(item.val);
                break;
            }
        }
    }
done:
    // A lower bound relying on an active ancestor is valid only here.
    // Once that ancestor itself has failed we can retain the window's
    // lower bound. Never export any stronger path-dependent conclusion.
    if (r.conditional()) {
        assert(r.nomate());
        // In a joint proof a zero anchor can also stand for an earlier
        // claim on the input line. Only the whole group can close it.
        if (joint && !ply) return r;
        r.discharge(ply);
        if (r.conditional()) return r;
        r.len = std::uint16_t(limit+2);
    }
    // Free captures were proved against this window. They need not fit
    // the potentially smaller maximum of the real replies.
    if (!attacking && joint && r.mate()) r.len = std::uint16_t(limit+1);
    store_limit(key,h,limit,r,budget.stats.nodes-start);
    return r;
}

bool Solver::Impl::can(Board& b, Side turn, int limit, int ply, std::uint16_t* witness) {
    // Side proofs later used to tighten a long line may outlive their
    // checks in the main table. Keep evicted wins for those replays.
    if (long_line && !replaying && !history.restricted() && !frame_offset)
        archive.enabled = true;
    if (witness) *witness = 0;
    if (limit < (turn == Attack ? 1 : ending(b))) return false;
    limit = round_limit(limit,turn);
    if (limit < (turn == Attack ? 1 : ending(b))) return false;
    const Key key = position_key(b.key,turn);
    auto v = at_limit(key,b.hand[Attack],turn,limit,1,1);
    if (v.solved()) return v.mate();
    v = turn == Attack ? bounded<Attack>(b,limit,ply,Inf,Inf,ply)
                       : bounded<Defend>(b,limit,ply,Inf,Inf,ply);
    // Only an existential result from this very window supplies a
    // witness. An interval hit above can have an unrelated ordering hint.
    if (witness && (turn==Attack ? v.mate() : v.nomate())) *witness = v.best;
    return v.mate();
}

// A replacement in the proof table may erase a short continuation while
// leaving a longer one on the same board. Recover the short check under
// the original legal-move bound, independently of any tsume score cache.
Value Solver::Impl::restore_check(Board b, int remaining, int base) {
    // A lost attack entry can leave a completely usable proof under
    // each reply to one of its checks. Reconnect small gaps first.
    // Consider only ordinary checks on a history-free legal search.
    if (archive.checks_only && !history.restricted() && !history.watch &&
        !joint && !frame_offset && remaining>0) {
        auto lookup = [&](Side s,int left) {
            auto v = raw_value(b,s);
            if (v.mate() && v.len<=left) return v;
            return archive.find(position_key(b.key,s),b.hand[Attack],left,false);
        };
        int allowance = 4096;
        auto reconnect = [&](auto&& self,int ply,int left,int fuel) -> Value {
            auto fail = Value::estimate(1,1,0);
            if (left<1 || ply+2>=MaxPly || allowance<=0) return fail;
            auto& checks = frame(ply).moves();
            b.generate(Attack,checks);
            if (Move m = b.mate_one(checks)) return Value::win(b.hand[Attack],1,m.code);
            if (!fuel) return fail;
            auto& replies = frame(ply+1).moves();
            for (Move m : checks) {
                if (--allowance<0) break;
                b.play(Attack,m);
                budget.visit(ply+1);
                auto ready = lookup(Defend,left-1);
                bool ok = true;
                int height = 1;
                if (ready.mate()) height += ready.len;
                else {
                    b.generate(Defend,replies);
                    for (Move d : replies) {
                        if (left<3 || --allowance<0) { ok = false; break; }
                        b.play(Defend,d);
                        budget.visit(ply+2);
                        auto v = lookup(Attack,left-2);
                        if (!v.mate()) v = self(self,ply+2,left-2,fuel-1);
                        b.undo(Defend,d);
                        if (!v.mate()) { ok = false; break; }
                        height = std::max(height,int(v.len)+2);
                    }
                }
                b.undo(Attack,m);
                if (ok) return Value::win(b.hand[Attack],height,m.code);
            }
            return fail;
        };
        for (int r=1; r<=2 && allowance>0; ++r) {
            auto v = reconnect(reconnect,base,remaining,r);
            if (v.mate()) return v;
        }
    }
    struct Restore {
        Impl& engine;
        Rules saved_rules;
        Bounds saved_bounds;
        ~Restore() {
            engine.rules = saved_rules;
            engine.bounds = std::move(saved_bounds);
        }
    } restore{*this,rules,std::move(bounds)};
    rules = Rules::Legal;
    bounds.reset(64*1024);
    auto proof = bounded<Attack>(b,score(remaining),base,Inf,Inf,base);
    if (!proof.mate() || !proof.best) throw Stop{"inconsistent proof"};
    return Value::win(b.hand[Attack],length(bound(proof)),proof.best);
}

// The defender drops a piece and the attacker captures it immediately,
// returning it to the defender's hand. The board after this pair is the
// same for all piece types on the same square. The pair costs zero plies.
// Require the capturing man to check directly (or to give double check):
// another such pair must then strictly shorten the checking ray.
bool Solver::Impl::neutral(Board& b, Move drop, int limit, int ply, BlockTake* witness,
                           bool early) {
    if (limit < ending(b)) return false;
    if (ply+2 >= MaxPly) throw Stop{"depth"};
    const Bits allowed = witness ? witness->from : neutral_origins(b);
    b.play(Defend,drop);
    if (early && history.banned(position_key(b.key,Attack),b.hand[Attack])) {
        b.undo(Defend,drop);
        return false;
    }
    MoveList& takes = frame(ply+1).moves();
    generate(b,Attack,takes);
    bool result = false;
    for (Move m : takes) {
        if (m.to()!=drop.to() || !(allowed & bit(m.from()))) continue;
        b.play(Attack,m);
        b.give_back(drop.before);
        Bits ch = b.checkers(Defend);
        if ((ch & bit(drop.to())) || many(ch)) {
            if (witness) witness->move = m;
            // Before the real capture, try a cached upper bound first.
            // Only spend search nodes on a return to the verified line.
            // A match is a hint. Even immediately after the intended
            // check the current prefix restrictions must still hold.
            if (early && (!history.remaining() ||
                history.find(position_key(b.key^history.salt,Defend),
                             b.hand[Attack],history.verified)<=history.end))
                result = at_limit(position_key(b.key,Defend),b.hand[Attack],
                                  Defend,limit,1,1).mate();
            else if (witness && !ply && limit>=score(96) && !history.restricted() &&
                     !history.watch && !joint && retraced.empty() && !frame_offset) {
                // A thematic annotation may need to refute a long mate
                // with the original slider. Try a physical escape on
                // the virtual board, then recheck the exact bound.
                // Keep the list of captures at ply+1 intact.
                Board copy = b;
                if (!try_nodes(262'144,[&] { result = can(copy,Defend,limit,ply+2); })) {
                    scout(b,Defend,ply+2,LongEscape,Inf);
                    result = can(b,Defend,limit,ply+2);
                }
            } else result = can(b,Defend,limit,ply+2);
        }
        b.reclaim(drop.before);
        b.undo(Attack,m);
        if (result) break;
    }
    b.undo(Defend,drop);
    return result;
}

// Process interposition squares outward from the king. B is the longest
// valid reply seen so far, including meaningful blocks on closer squares, or
// the terminal score if there are none. Suppress a square only if a neutral capture costs <= B.
// Comparing against the caller's (possibly very loose) bound alone can
// remove a meaningful interposition and leave no playable principal line.
bool Solver::Impl::blocks_are_futile(Board& b, const MoveList& moves, Move drop,
                                      int low, int high, int ply, BlockTake* witness) {
    // The ordered list starts with this square only when there is no
    // flight, board move or closer block. Then B is the terminal score.
    // A more generous window could force a long, irrelevant search.
    if (moves.size && moves.moves[0].is_drop() && moves.moves[0].to()==drop.to())
        return neutral(b,drop,ending(b),ply,witness);
    if (neutral(b,drop,low,ply,witness)) return true;
    // The other replies may lose quickly, even when a distant block
    // starts another lap or an adjacent block buys many more moves.
    // Try to prove B <= split < V before solving the virtual position
    // at the full depth. Neither an interrupted probe nor V > split
    // alone says whether the interposition is futile.
    const int dist = distance(drop.to(),b.king[Defend]);
    const bool near = !replaying && !joint && !history.restricted() && dist==1 &&
                      high>=score(16) && high<=score(64);
    const bool far = replaying && high>=score(96) && dist>=2;
    if (!ply && low==3 && (near || far)) {
        const int split = score(near ? 10 : 32);
        Board copy = b;
        bool longer = false;
        if (try_nodes(near ? 65'536 : 180'000,[&] {
            longer = prior_within(copy,moves,drop.to(),split,ply) &&
                     !neutral(copy,drop,split,ply,witness);
        }) && longer) return false;
    }
    if (high <= low || !neutral(b,drop,high,ply,witness)) return false;
    while (low < high) {
        int mid = low + (high-low)/2;
        if (prior_within(b,moves,drop.to(),mid,ply)) {
            high = mid;
            if (high <= low || !neutral(b,drop,high,ply,witness)) return false;
        } else {
            low = mid+1;
            if (neutral(b,drop,low,ply,witness)) return true;
        }
    }
    return true;
}

// Is the resistance before this square at most limit? The drop under
// test cannot justify itself or another piece type on its own square.
bool Solver::Impl::prior_within(Board& b, const MoveList& moves, int square, int limit, int ply) {
    Bits ignored = 0;
    int base = ending(b);
    for (Move m : moves) {
        if (m.is_drop() && m.to()==square) break;
        if (ignored & bit(m.to())) continue;
        bool moving = b.lone_interposition(m);
        if (!m.is_drop() && !moving) base = 3;
        b.play(Defend,m);
        bool win = can(b,Attack,limit-2,ply+1);
        b.undo(Defend,m);
        if (win || (moving && board_block_futile(b,m,limit,ply))) continue;
        if (!m.is_drop()) return false;
        if (blocks_are_futile(b,moves,m,base,limit,ply)) ignored |= bit(m.to());
        else if (!short_recapture(b,moves,m,base,limit,limit,ply)) return false;
    }
    return true;
}

// The original slider can move next to the king to take the block.
// If the king takes it back, the extra piece may be necessary in that
// *shorter* variation. On every other flight prove mate with the piece
// returned. The caller has already excluded a real mate within limit
// (including both plies) and an ordinary neutral take for the square.
bool Solver::Impl::short_recapture(Board& root, const MoveList& original, Move drop,
                                    int low, int high, int limit, int ply) {
    limit = round_limit(limit,Defend);
    const int n = length(limit);
    if (n<4 || high<score(n,true) || distance(root.king[Defend],drop.to())!=1) return false;
    if (ply+3>=MaxPly) throw Stop{"depth"};
    const int checker = first(root.checkers(Defend));
    Board b = root;
    b.play(Defend,drop);
    if (history.banned(position_key(b.key,Attack),b.hand[Attack])) return false;
    auto& checks = frame(ply+1).moves();
    generate(b,Attack,checks);
    // prior_within reuses this frame. Only promotion can distinguish
    // two legal takes by the original checker.
    std::array<Move,2> takes{};
    for (Move m : checks)
        if (m.from()==checker && m.to()==drop.to()) takes[m.promotes()] = m;
    for (Move take : takes) {
        if (!take) continue;
        b.play(Attack,take);
        const bool candidate = recapturable(b,checker,take) &&
            b.checkers(Defend)==bit(take.to()) &&
            !history.banned(position_key(b.key,Defend),b.hand[Attack]) &&
            !history.banned(position_key(b.key,Defend),root.hand[Attack]);
        if (candidate) {
            auto& replies = frame(ply+2).moves();
            generate(b,Defend,replies);
            Move recapture{};
            bool common = false;
            int need = score(n,true);
            for (Move m : replies) {
                if (m.before!=King) { need = Infinity; break; }
                if (m.to()==take.to()) recapture = m;
                else if (original.find(m.code)) common = true;
                else { need = Infinity; break; }
            }
            if (common && recapture && need<=high) {
                // A tie with surplus is still a tie in length. Require
                // at least two fewer plies after the king recaptures.
                b.play(Defend,recapture);
                bool short_line = can(b,Attack,score(n-2)-2,ply+3);
                b.undo(Defend,recapture);
                if (short_line) {
                    for (Move m : replies) {
                        if (m==recapture) continue;
                        b.play(Defend,m);
                        if (!can(b,Attack,score(n,true)-2,ply+3)) need = Infinity;
                        b.give_back(drop.before);
                        if (need<=high && !can(b,Attack,need-2,ply+3)) {
                            if (need==score(n,true) && high>=score(n) &&
                                can(b,Attack,score(n)-2,ply+3)) ++need;
                            else need = Infinity;
                        }
                        b.reclaim(drop.before);
                        b.undo(Defend,m);
                        if (need>high) break;
                    }
                    if (need<=high && (low>=need || !prior_within(root,original,drop.to(),need-1,ply))) {
                        // Establish a strictly longer main variation
                        // independently of the caller's ancestor cuts
                        // and any requirement of a surplus at n plies.
                        b.undo(Attack,take);
                        if (can(b,Attack,score(n)-2,ply+1)) return false;
                        return true;
                    }
                }
            }
        }
        b.undo(Attack,take);
    }
    return false;
}

int Solver::Impl::optimal(Board& b, Side turn, int upper, int ply) {
    int low = turn == Attack ? 1 : ending(b);
    if (upper >= Infinity) throw Stop{"depth"};
    // In a composed problem the first proof is often already near the
    // optimum. Try one shorter solution before searching the whole interval.
    if (upper - low >= 4) {
        if (can(b,turn,upper-4,ply)) upper -= 4;
        else low = upper-3;
    }
    while (low < upper) {
        int mid = low+(upper-low)/2;
        if (can(b,turn,mid,ply)) upper = mid;
        else low = mid+1;
    }
    return upper;
}

void Solver::Impl::store_exact(const Board& b, Side turn, int value, std::uint16_t best) {
    auto key = position_key(b.key,turn);
    store_limit(key,b.hand[Attack],value,below(value,best),65535);
    store_limit(key,b.hand[Attack],value-1,above(value,best),65535);
}

// Only a sufficient upper bound is needed for a positive "within" result.
// An attacking move inherits the bound of its child. At a defensive node
// the example reply tells us which bound to try, but *all* replies must
// fit it. Keep the old proved bound whenever the tighter one fails.
int Solver::Impl::tighten(Board b, std::span<const Move> line, std::span<const int> upper) {
    Side turn = Defend;
    int value = ending(b);
    for (int i=int(line.size())-1; i>=0; --i) {
        turn = other(turn);
        b.undo(turn,line[i]);
        int guess = value+2;
        value = upper[i];
        if (guess<value && (turn==Attack || can(b,turn,guess,0))) value = guess;
        store_limit(position_key(b.key,turn),b.hand[Attack],value,below(value,line[i].code),65535);
    }
    return value;
}

// Recovering the entire proof of a side reply can cost more than
// tightening it. Follow available checks until the first missing one.
// A reply chosen here only suggests a path. Its parent still has to be
// proved against *every* defence, including drops not on this path.
bool Solver::Impl::fragment_within(Board b, Value root, int sufficient, int levels) {
    assert(replaying && long_line && !joint && !history.restricted() && root.mate());
    Side turn = Attack;
    Value v = root;
    std::vector<Move> line;
    std::vector<int> upper;
    std::vector<std::pair<Key,Hand>> seen;
    bool terminal = false;
    auto lookup = [&](const Board& pos, Side s) {
        auto value = raw_value(pos,s);
        if (!value.mate())
            value = archive.find(position_key(pos.key,s),pos.hand[Attack],MaxPly,false);
        return value;
    };
    for (int i=0; i<std::min(MaxPly-1,int(root.len)+2); ++i) {
        auto state = std::pair{position_key(b.key,turn),b.hand[Attack]};
        if (std::find(seen.begin(),seen.end(),state)!=seen.end()) break;
        seen.push_back(state);
        budget.visit(0,&b);
        MoveList moves;
        generate(b,turn,moves);
        if (!moves.size) {
            terminal = turn==Defend;
            break;
        }
        Move m = v.mate() ? moves.find(v.best) : Move{};
        if (turn==Attack) {
            if (!m) m = b.mate_one(moves);
        } else {
            // A long proof after a drop may just repeat the chase.
            // Prefer a comparable flight, without changing any bound.
            int best = -1;
            for (Move reply : moves) {
                b.play(Defend,reply);
                auto child = lookup(b,Attack);
                b.undo(Defend,reply);
                if (!child.mate()) continue;
                int rank = reply.is_drop() ? child.len/2 : child.len;
                if (rank>best) {
                    m = reply;
                    best = rank;
                }
            }
        }
        if (!m) break;
        upper.push_back(v.mate() ? score(v.len) : Infinity);
        line.push_back(m);
        b.play(turn,m);
        turn = other(turn);
        v = lookup(b,turn);
    }
    // reply_within starts at a defending position. A partial fragment
    // gives no bound at its end, even if it looks short enough.
    if (turn!=Defend && !line.empty()) {
        b.undo(Defend,line.back());
        line.pop_back();
        upper.pop_back();
    }
    return !line.empty() && reply_within(b,line,upper,sufficient,levels,terminal);
}

// A nested reply only has to meet its parent's ceiling. Work backwards
// with that ceiling, even when the recovered line is too long. A later
// failure does not refute an earlier position: the attacker could take
// a shortcut, or the defender's reply could be a futile interposition.
// Only a successful check of the root supplies the requested bound.
bool Solver::Impl::reply_within(Board b, std::span<const Move> line, std::span<const int> upper,
                                int sufficient, int levels, bool terminal) {
    assert(replaying && long_line && !joint && line.size()==upper.size());
    bool fits = terminal && ending(b)+score(int(line.size()))<=sufficient;
    Side turn = Defend;
    for (int i=int(line.size())-1; i>=0; --i) {
        turn = other(turn);
        Move m = line[i];
        b.undo(turn,m);
        int limit = sufficient-score(i);
        bool inherited = turn==Attack && fits;
        fits = false;
        if (limit<(turn==Attack ? 1 : ending(b))) continue;
        Key key = position_key(b.key,turn);
        Hand hand = b.hand[Attack];
        const auto& entry = bounds.get(key,hand);
        if (entry.matches(key,hand) && (entry.high<=limit || entry.low>limit)) {
            fits = entry.high<=limit;
        } else if (inherited || upper[i]<=limit) {
            int bound = std::min(limit,upper[i]);
            std::uint16_t move = inherited && bound==limit ? m.code : 0;
            store_limit(key,hand,bound,below(bound,move),65535);
            fits = true;
        } else {
            auto prove = [&](Board& pos) {
                return turn==Defend && levels>1 && limit>=score(96)
                    ? refine_replies(pos,m,limit,levels) : can(pos,turn,limit,0);
            };
            if (checking_retraces || sufficient>=score(512)) fits = prove(b);
            else {
                // Skip a costly suffix. A different earlier check can
                // still prove the entire reply within the ceiling.
                Board copy = b;
                try_nodes(200'000,[&] { fits = prove(copy); });
            }
        }
    }
    return fits;
}

// A different defence may force one or more extra circuits. Conversely,
// after minimising a long suffix, a previously expensive reply may now
// have a much shorter physical proof. Rebuild such branches separately
// when the first window stalls. Only the final test of *all* defences
// can accept the target. A stop on one branch supplies no bound.
bool Solver::Impl::refine_replies(Board& b, Move principal, int target, int levels,
                                   std::uint16_t* witness, std::span<const Loop> known,
                                   std::span<const Move> supplied) {
    assert(long_line && !joint && history.end<0 && levels>1);
    // Give a possible shortcut to the supplied line time for its usual
    // three-million-node test before trying to recover other proofs.
    // With a replayed list of moves, the trial can follow the list
    // directly. A generated side line has no supplied moves. Let it
    // refine nested replies within its original, decreasing budget.
    bool local = (replaying && !supplied.empty()) || history.prior;
    // A long nested reply can run through the same set of blocks
    // on each lap. Try the other drops before spending a full window.
    int allowance = 350'000;
    if (local) allowance = 600'000;
    else if (defence_at>=0 && supplied_length) allowance = 4'000'000;
    else if (replaying && target>=score(checking_retraces ? 512 : 96)) allowance = 12'000;
    bool fits;
    if (try_nodes(allowance,[&] {
        Board copy = b;
        fits = can(copy,Defend,target,0,witness);
    })) return fits;

    // A bishop circuit can have dozens of blocks and hundreds of
    // plies. Try a single physical proof for the whole family before
    // searching the length window separately at each destination.
    if (defence_at>0 && defence_at+2<int(supplied.size()) && supplied[defence_at]==principal &&
        principal.is_drop() && principal.before==Pawn && supplied[defence_at-1].is_drop() &&
        supplied[defence_at-1].before==Bishop && supplied[defence_at+2].before==Tokin &&
        target>=score(128) && !replaying && !checking_retraces &&
        !history.watch && retraced.empty() && rules!=Rules::Legal &&
        table.maximum*sizeof(Bucket)<=(512u<<20)) {
        bool repaired = false;
        try_nodes(318'000'000,[&] {
            repaired = repair_strategy(b,supplied,target,defence_at);
        });
        if (repaired) return true;
    }
    if (defence_at>=0 && principal.is_drop() && rules!=Rules::Legal) {
        if (auto outcome = retry_blocks(b,principal,target,witness,known,supplied))
            return *outcome;
    }
    // A previously proved circuit may have a counterpart with different
    // hands. Leave the live frames before testing it in the ordinary game.
    if (defence_at>=0 && !known.empty()) {
        auto trial = suggest_retrace(b,principal,target,known,supplied);
        if (trial.drop) throw trial;
    }

    const int at = defence_at;
    defence_at = -1;
    MoveList replies;
    window_moves(b,Defend,replies);
    for (Move m : replies) {
        if (m==principal) continue;
        auto active = budget.trial(b,m);
        Board after = b;
        after.play(Defend,m);
        Key k = position_key(after.key,Attack);
        Hand h = after.hand[Attack];
        if (at_limit(k,h,Attack,target-2,1,1).solved()) continue;
        if (at>=0 && at<int(supplied.size()) && supplied[at]==principal &&
            principal.before==King && m.is_drop() && target>=score(96) && !replaying &&
            !history.restricted() && !history.watch && !checking_retraces &&
            retraced.empty() && rules!=Rules::Legal) {
            bool held = false;
            try_nodes(12'000'000,[&] {
                held = capture_block_early(after,m,at,target-2,supplied);
            });
            if (held) continue;
        }
        if (at>=0 && supplied_length &&
            (local || m.before==King || (m.is_drop() && principal.is_drop() && m.before==principal.before))) {
            try_nodes(local ? 2'500'000 : 4'000'000,[&] { follow_reply(after,m,at,target); });
            if (at_limit(k,h,Attack,target-2,1,1).solved()) continue;
        }
        if (at>=0 && at<int(supplied.size()) && supplied[at]==principal &&
            principal.capture && m.to()==principal.to() && m.before==principal.before &&
            target>=score(128) && !replaying && !checking_retraces &&
            !history.watch && retraced.empty() && rules!=Rules::Legal &&
            table.maximum*sizeof(Bucket)<=(512u<<20)) {
            bool shortened = false;
            try_nodes(100'000'000,[&] {
                auto line = supplied.subspan(at);
                auto path = exchange_route(b,Defend,m,line,[&](const Board& node, Side) {
                    budget.visit(0,&node);
                    return true;
                });
                if (path.empty()) return;
                path.insert(path.end(),line.begin()+path.size(),line.end());
                shortened = repair_strategy(after,std::span(path).subspan(1),target-2);
            });
            if (shortened) {
                store_limit(k,h,target-2,below(target-2),65535);
                continue;
            }
        }
        // Collecting the checking piece can open a completely different
        // mating route. When even a separate window stalls, start a
        // physical proof at this reply with no moves from the old line.
        if (at>=0 && !supplied.empty() && m.before==King && m.capture &&
            count(after.occupied)>=24 && target>=score(96) &&
            !replaying && !checking_retraces && !history.watch && retraced.empty() &&
            rules!=Rules::Legal && table.maximum*sizeof(Bucket)<=(512u<<20)) {
            if (try_nodes(4'200'000,[&] {
                Board v = after;
                can(v,Attack,target-2,0);
            })) continue;
            bool shortened = false;
            try_nodes(57'000'000,[&] { shortened = repair_strategy(after,{},target-2); });
            if (shortened) {
                store_limit(k,h,target-2,below(target-2),65535);
                continue;
            }
        }
        // Further refinements below do not validate the unrestricted
        // proof against a fixed prefix. Stay in the original game.
        if (local) continue;
        auto proof = raw_value(after,Attack);
        if (!proof.mate()) continue;
        // A long physical proof inherited from another lap may conceal
        // a much shorter mate. Start with clean keys for this reply only,
        // sharing the existing allocation and the caller's node budget.
        // Retain only an upper bound actually met by the new strategy.
        if (at>=0 && !supplied.empty() && !replaying && !checking_retraces && !history.restricted() &&
            !history.watch && retraced.empty() && target>=score(96) &&
            score(proof.len)>target-2) {
            if (fresh_upper(after,target-2,3'000'000)) continue;
        }
        // A reply with room for several more laps can be much cheaper
        // to minimise in reverse than to rule out with one deep window.
        // Match the quarter-height tolerance used to choose the guide.
        // Nested searches always share the enclosing trial's limit.
        bool long_reply = proof.len>=256 && proof.len-proof.len/4>length(target);
        int next = levels-1;
        if (long_reply && m.is_drop() && target>=score(512)) {
            // An extra piece can end a chase almost immediately. Give
            // this short proof a chance before reconstructing a guide
            // hundreds of moves long.
            if (m.before!=Pawn) {
                bool short_win = false;
                try_nodes(250'000,[&] {
                    Board copy = after;
                    struct Reset {
                        bool& flag;
                        bool previous;
                        ~Reset() { flag = previous; }
                    } reset{direct_window,direct_window};
                    direct_window = true;
                    short_win = can(copy,Attack,score(33),0);
                });
                if (short_win) continue;
            }
            // Another block of the same kind can occur on every lap.
            // Allow one nested trial per remaining hand piece. Each
            // child shares its parent's node budget and cannot extend
            // the nesting limit a second time.
            if (!replaying)
                next = std::clamp(number(b.hand[Defend],m.before)+1,next,10);
        }
        const bool medium = target<score(512) && rules!=Rules::Legal &&
                            !checking_retraces && retraced.empty();
        int cap = medium ? (long_reply ? 32'000'000 : 16'000'000)
                         : (long_reply ? 160'000'000 : 24'000'000);
        try_nodes(cap,[&] {
            SideLine independent(*this);
            if (medium && proof.len>=64 && target-2>=score(64) && !history.restricted()) {
                bool fits = false;
                try_nodes(14'000'000,[&] {
                    fits = fragment_within(after,proof,target-2,next);
                });
                if (fits) {
                    store_limit(k,h,target-2,below(target-2),65535);
                    return;
                }
            }
            int high = refine_proof(after,Attack,proof,target-2,next);
            store_limit(k,h,high,below(high),65535);
        });
    }
    return can(b,Defend,target,0,witness);
}

// A real drop can be met by a sacrifice, then a capture, leaving the
// attacker with extra material. A king flight instead can rejoin a
// much longer suffix after just one check. Use a cached suffix to
// propose a score, then prove that no faster attack meets the flight.
bool Solver::Impl::flight_bound(const Board& b, int& guess, int high, Move& reply) {
    MoveList moves, checks;
    window_moves(b,Defend,moves);
    Move flight{};
    int target = guess;
    for (Move m : moves) {
        if (m.before!=King) continue;
        Board pos = b;
        pos.play(Defend,m);
        generate(pos,Attack,checks);
        int ceiling = Infinity;
        for (Move x : checks) {
            Key key = position_key(pos.key_after(Attack,x),Defend);
            Hand hand = pos.hand_after(Attack,x);
            const auto& e = bounds.get(key,hand);
            if (e.matches(key,hand) && e.low==e.high)
                ceiling = std::min(ceiling,int(e.high)+4);
        }
        if (ceiling>target && ceiling<=high) {
            flight = m;
            target = ceiling;
        }
    }
    if (!flight) return false;
    auto active = budget.trial(b,flight);
    Board pos = b;
    pos.play(Defend,flight);
    bool shorter = true;
    if (!try_nodes(12'000'000,[&] { shorter = can(pos,Attack,target-3,0); }) || shorter)
        return false;
    guess = target;
    reply = flight;
    return true;
}

// Refine the first proof backwards. The line only suggests which position
// to solve next. At an attack any one child gives an upper bound. At a
// defence a real reply gives a lower bound, except for a possible futile
// interposition. The latter can disappear when the score is minimised.
// The default sufficient score (-2) is impossible even at a terminal
// position and requests the exact minimax value.
int Solver::Impl::refine_proof(Board b, Side turn, Value root, int sufficient, int levels,
                               std::vector<Move>* verified) {
    if (verified) verified->clear();
    Result proof;
    std::vector<int> bounds_on_path;
    // In a short proof the longest drop may cost the attacker an entire
    // extra sequence. Minimising a nearby flight first leaves that sequence
    // cold for every subsequent window. Keep the drop on the path. For a
    // long chase, skipping a series of drops can save whole circuits.
    bool guide = sufficient>=-1 || (rules!=Rules::Legal && (root.len>=64 || long_line));
    auto line = guide ? ProofLine::Guide : ProofLine::Longest;
    recover(b,turn,root,proof,line,&bounds_on_path);
    return refine_path(b,turn,std::move(proof),std::move(bounds_on_path),sufficient,levels,verified);
}

// Try a physical proof without inheriting the old move ordering. The
// unadjusted length (even counting futile blocks) gives an upper bound.
// Never transfer a failure, an estimate or a lower bound between games.
bool Solver::Impl::fresh_upper(Board b, int target, int nodes) {
    assert(!history.restricted() && !history.watch && !joint && retraced.empty());
    const Key k = position_key(b.key,Attack);
    b.key ^= -++history.attempts*History::multiplier;
    auto proof = scout(b,Attack,0,nodes,Inf);
    if (!proof.mate() || score(proof.len)>target) return false;
    store_limit(k,b.hand[Attack],target,below(score(proof.len),proof.best),65535);
    return true;
}

// If the common window is expensive, a different reply may have
// its original (long) physical proof. Shorten that proof from its
// leaves. Keep only proved bounds. The final parent test
// still considers every reply, including all interpositions.
bool Solver::Impl::fit_alternatives(Board& b, Move principal, int target, bool pawn_block) {
    bool fits = false;
    if (try_nodes(pawn_block ? 300'000 : 262'144,[&] {
        Board copy = b;
        fits = can(copy,Defend,target,0);
    })) return fits;
    const int limit = target-2;
    const auto until = budget.stats.nodes + (pawn_block ? 64'000'000 : 1'000'000);
    MoveList replies;
    b.generate(Defend,replies);
    for (Move d : replies) {
        if (budget.stats.nodes>=until) break;
        if (d==principal || d.is_drop()!=pawn_block) continue;
        // A single adjacent pawn block in a repeated chase can give
        // the attacker an extra pawn for the entire suffix. A proof
        // two plies longer than the flight may still be optimal. Work
        // back from its leaves before opening a deep parent window.
        if (pawn_block && (d.before!=Pawn || distance(d.to(),b.king[Defend])!=1)) continue;
        auto active = budget.trial(b,d);
        Board child = b;
        child.play(Defend,d);
        const Key key = position_key(child.key,Attack);
        const Hand hand = child.hand[Attack];
        if (at_limit(key,hand,Attack,limit,1,1).solved()) continue;
        auto proof = raw_value(child,Attack);
        if (!proof.mate() || (pawn_block && proof.len!=length(limit)+2)) continue;
        const auto left = until-budget.stats.nodes;
        try_nodes(pawn_block ? left : std::min<std::uint64_t>(500'000,left),[&] {
            SideLine trial(*this);
            long_line = false;
            int upper = refine_proof(child,Attack,proof,pawn_block ? -2 : limit,1);
            if (upper<=limit) store_limit(key,hand,upper,below(upper),65535);
        });
        if (pawn_block) break;
    }
    return can(b,Defend,target,0);
}

// The old longest defence became shorter than another reply. Follow
// the suggested reply's own proof backwards, allowing one more switch
// on that path. The hint can be stale, and even a real long resistance
// might be a futile block. Return only a guess for the parent's window.
int Solver::Impl::rival_score(const Board& b, Move old, int low, int high, int levels) {
    MoveList replies;
    b.generate(Defend,replies);
    Move m = replies.find(hint(b,Defend));
    if (!m || m==old) return -1;
    auto active = budget.trial(b,m);
    Board child = b;
    child.play(Defend,m);
    auto proof = raw_value(child,Attack);
    if (!proof.mate()) return -1;
    const int physical = score(proof.len,proof.hand!=child.hand[Attack])+2;
    if (physical<low || physical>high+score(24)) return -1;
    // A closer interposition can bypass a whole series of drops. If
    // its own proof is still long, a broad window at the parent can
    // end up solving the same chase for each intervening square. Give
    // this branch more time to establish reusable suffix bounds. Its
    // score still only chooses the next comparison at the parent.
    const bool closer = old.is_drop() && m.is_drop() &&
                        distance(m.to(),b.king[Defend])<distance(old.to(),b.king[Defend]);
    const bool extend = closer && high>=score(48) && !replaying;
    int guess = -1;
    try_nodes(extend ? 50'000'000 : 5'000'000,[&] {
        SideLine trial(*this);
        long_line = false;
        guess = refine_proof(child,Attack,proof,-2,std::min(1,levels-1))+2;
    });
    // Several drops may have inherited the same long chase. Proving
    // them short independently can save a deep comparison on each one.
    if (!replaying && guess>=score(32) && low<=guess && guess<=high) {
        try_nodes(524'288,[&] {
            for (Move d : replies) {
                if (!d.is_drop() || d==m) continue;
                Board q = b;
                q.play(Defend,d);
                Key k = position_key(q.key,Attack);
                if (!at_limit(k,q.hand[Attack],Attack,guess-2,1,1).solved())
                    fresh_upper(q,guess-2,65'536);
            }
        });
    }
    return guess;
}

namespace {
// Grouping lower bounds across a long chase pays off when the same
// checks and replies recur. On a shorter line with changing material,
// testing the siblings of each check separately is often cheaper.
// This selects a proof procedure only. Neither one skips an obligation.
bool group_checks(std::span<const Move> line) {
    if (line.size()>=192) return true;
    std::size_t repeated = 0;
    for (std::size_t i=2; i+1<line.size(); i+=2) {
        for (std::size_t j=0; j<i; j+=2) {
            if (line[i]!=line[j] || line[i+1]!=line[j+1]) continue;
            if (++repeated*8>=line.size()/2) return true;
            break;
        }
    }
    return false;
}
}  // namespace

int Solver::Impl::refine_path(Board b, Side turn, Result proof, std::vector<int> bounds_on_path,
                              int sufficient, int levels, std::vector<Move>* verified, int ceiling) {
    // A local comparison only distinguishes scores up to ceiling-1.
    // Above it even a proved physical mate supplies no exact score.
    const bool clipped = ceiling<Infinity;
    assert(!clipped || (!verified && sufficient<0));
    if (!bounds_on_path.empty() && bounds_on_path.front()<=sufficient)
        return bounds_on_path.front();
    // The recovered line is just a legal path. Its positions let a
    // refutation refer to earlier chases, but no length or surplus is
    // assumed for the suffix. Do not displace a caller's own history.
    // Joint bounds and history always number the first *attack* zero.
    // For a checked root we can still group its entire attacking suffix.
    const int offset = turn==Defend;
    const bool minimising = verified || (replaying && sufficient< -1 && !long_line);
    const bool group = !clipped && levels>0 && proof.length>=96 &&
                       rules!=Rules::Legal && !history.restricted() &&
                       (!minimising || long_line || group_checks(std::span(proof.pv).subspan(offset)));
    if (group && !long_line) shorten_guide(b,turn,proof,bounds_on_path);
    struct Reset {
        Impl& e;
        bool active;
        Guide saved;
        std::span<const Move> guide;
        ~Reset() {
            e.refinement = saved;
            e.budget.guide = guide;
            if (active) {
                e.long_line = false;
                e.history.reset();
            }
        }
    } reset{*this,group,refinement,budget.guide};
    if ((verified || clipped) && !b.search_ply) budget.guide = proof.pv;
    if (group) history.reset();
    int at = -offset;
    for (Move m : proof.pv) {
        if (group) {
            if (at>=0) history.add(at,position_key(b.key,turn),b.hand[Attack]);
            ++at;
        }
        b.play(turn,m);
        turn = other(turn);
    }
    // Side branches are searched after an ordinary window stalls.
    // Try only a bounded pass at the caller's target before falling
    // back to exact values at every position.
    if (group && long_line && replaying && sufficient>=score(96)) {
        bool fits = false;
        try_nodes(sufficient>=score(512) ? 12'000'000 : 9'000'000,[&] {
            fits = reply_within(b,proof.pv,bounds_on_path,sufficient,levels);
        });
        if (fits) return sufficient;
    }
    if (!long_line && score(proof.length,proof.surplus)<=sufficient) {
        int upper = tighten(b,proof.pv,bounds_on_path);
        if (upper<=sufficient) return upper;
    }
    if (group) {
        history.add(at,position_key(b.key,turn),b.hand[Attack]);
        long_line = true;
    }
    int established = int(proof.pv.size()), total = -1;
    int through = established;
    bool shortcut = false;
    int value = ending(b);
    if (verified && !joint && !history.restricted() && !history.watch && !wide_window &&
        !checking_retraces && retraced.empty() && defence_at<0 &&
        rules!=Rules::Legal)
        refinement = {proof.length,10'000'000};
    for (int i = int(proof.pv.size())-1; i>=0; --i) {
        Move m = proof.pv[i];
        turn = other(turn);
        b.undo(turn,m);
        if (verified || clipped) budget.mark("optimality",i+1,m);
        // A different optimal defence can rejoin an already checked
        // suffix many moves later. Reuse its score in either direction.
        Key k = position_key(b.key,turn);
        const auto& cached = bounds.get(k,b.hand[Attack]);
        if (cached.matches(k,b.hand[Attack]) && cached.low==cached.high) {
            value = cached.low;
            through = i;
            continue;
        }
        int low = turn==Attack ? 1 : ending(b);
        int high = std::min(bounds_on_path[i],ceiling);
        int guess = std::min(value+2,ceiling);
        const bool splittable = !history.restricted();
        const bool separate = !group && levels>0 && proof.length<=64 && splittable &&
                              !joint && !history.watch && !replaying && !long_line &&
                              rules!=Rules::Legal && guess>=score(20) && guess<=score(50) && defence_at<0;
        if (turn==Attack) {
            high = std::min(high,guess);
            // An ordinary reply can change the minimax value partway
            // through the interval. Keep both the interval's start and
            // its score, and only use it when it covers this new claim.
            if (group && i>=2+offset && high>1 && high+score(i)<Infinity &&
                (i<established || total<high+score(i))) {
                auto attacks = std::span(proof.pv).subspan(offset);
                int first;
                bool confirmed = confirm_attack(b,i-offset,attacks,high,first,shortcut);
                first += offset;
                if (first<=i) {
                    established = first;
                    total = high+score(i);
                    shortcut = false;
                }
                if (confirmed) low = high;
                else --high;
            } else if (i>=established && total>=high+score(i)) low = total-score(i);
            else if (separate && high==guess) {
                if (split_attack(b,high-1,std::span(proof.pv).subspan(i),nullptr)) --high;
                else low = high;
            } else if (!can(b,turn,high-1,0)) low = high;
            else --high;
        } else {
            bool may_ignore = rules!=Rules::Legal &&
                              (m.is_drop() || b.lone_interposition(m) || longer_reply(b,m));
            if (group && m.is_drop() && guess+4<high && flight_bound(b,guess,high,m))
                may_ignore = false;
            if (!may_ignore) low = guess;
            if (guess < high) {
                const bool pawn_block = group && m.before==King && number(b.hand[Defend],Pawn) &&
                                        guess>=score(36) && high<=guess+score(2);
                bool fits;
                if (separate && guess>=score(31)) fits = split_defence(b,guess,nullptr);
                else if (verified && levels>0 && refinement.plies && !replaying && !direct_window &&
                         guess>=score(20) && guess<score(96) && (!group || pawn_block))
                    fits = fit_alternatives(b,m,guess,pawn_block);
                else if (!group || levels<=1 || guess<score(96)) fits = can(b,turn,guess,0);
                else if (!replaying && levels==RefinementLevels && i>=offset)
                    fits = check_defences(b,i-offset,m,guess,&shortcut);
                else fits = refine_replies(b,m,guess,levels);
                if (fits) high = guess;
                else low = guess+1;
            }
            if (may_ignore && high==guess) {
                if (!can(b,turn,guess-1,0)) low = guess;
                else --high;
            }
        }
        if (low > high || high >= Infinity) throw Stop{"inconsistent proof bounds"};
        if (low<high && minimising && !clipped && high>=score(25) &&
            !wide_window && !joint && !history.restricted() && !history.watch &&
            !checking_retraces && retraced.empty() && defence_at<0 && rules!=Rules::Legal) {
            // The first comparison may have proved a much stronger
            // bound than the single yes/no answer that we requested.
            auto narrow = [&] {
                const auto& e = bounds.get(k,b.hand[Attack]);
                if (!e.matches(k,b.hand[Attack])) return;
                low = std::max(low,int(e.low));
                high = std::min(high,int(e.high));
                if (low>high) throw Stop{"inconsistent proof bounds"};
            };
            narrow();
            if (turn==Defend && low>guess && levels>0 && high-low>=10) {
                const int rival = rival_score(b,m,low,high,levels);
                narrow();
                if (low<=rival && rival<=high && low<high) {
                    if (rival<high) {
                        if (can(b,Defend,rival,0)) high = rival;
                        else low = rival+1;
                    }
                    if (rival==high && low<high) {
                        if (can(b,Defend,rival-1,0)) --high;
                        else low = high;
                    }
                }
            } else if (turn==Attack && !long_line) {
                // The new winning check often reuses almost the whole
                // suffix. Reduce the proved upper bound in small steps
                // before asking a much harder question at half depth.
                int step = 1;
                for (int j=0; j<32 && low<high; ++j) {
                    const int at = round_limit(std::max(low,high-step),turn);
                    if (at<low) break;
                    if (!can(b,turn,at,0)) {
                        low = at+1;
                        break;
                    }
                    high = at;
                    narrow();
                    step = std::min(8,2*step);
                }
            }
        }
        while (low < high) {
            int mid = low + (high-low)/2;
            if (can(b,turn,mid,0)) high = mid;
            else low = mid+1;
        }
        value = high;
        if (value==ceiling) {
            // This is only a lower bound. Preserve any independent
            // upper bound and let deeper windows refine it later.
            store_limit(k,b.hand[Attack],ceiling-1,above(ceiling),65535);
            continue;
        }
        // Both endpoints of this move have exact values. A regular
        // move is optimal if it preserves the score, including surplus.
        // For a block we also need to verify that it counts as a reply.
        // Do that while the continuation is hot. A later table reset
        // could otherwise make reconstruction as expensive as solving.
        if (verified) {
            if (!separate || value!=guess || budget.stats.nodes<8'000'000) through = i;
            else if (turn==Defend && (m.is_drop() || b.lone_interposition(m))) {
                bool effective = false;
                if (!try_nodes(1'000'000,[&] {
                    Board copy = b;
                    effective = !futile(copy,m,value);
                }) || !effective) through = i;
            }
        }
        store_exact(b,turn,value,value==guess ? m.code : hint(b,turn));
    }
    if (verified) verified->assign(proof.pv.begin(),proof.pv.begin()+through);
    return value;
}

// For a long query, first look for a strategy near the requested length.
// Especially on a long cycle, following it backwards avoids solving the
// same positions at hundreds of different remaining lengths. Without a
// close proof, use the ordinary bounded search.
bool Solver::Impl::root_window(Board& b, Side turn, int limit, int* exact) {
    if (!wide_window && !exact && limit>=score(13,true) && limit<=score(25) &&
        turn==Attack && rules!=Rules::Legal && !history.restricted() && !history.prior &&
        !history.watch && !joint && !supplied_length && retraced.empty() &&
        b.king[Attack]==None && count(b.occupied)<=18 && nonpawn_count(b.hand[Attack])>=4 &&
        (b.hand[Attack] & (field(Bishop)|field(Rook)))) {
        // Leave cheap windows alone. If the first search stalls, the same
        // bounds remain valid when we change the order and thresholds.
        bool fits = false;
        if (try_nodes(350'000,[&] {
            Board copy = b;
            fits = can(copy,turn,limit,0);
        })) return fits;
        assert(!wide_window);
        struct Restore {
            Impl& engine;
            bool direct;
            ~Restore() {
                engine.direct_window = direct;
                engine.wide_window.reset();
            }
        } restore{*this,direct_window};
        wide_window = std::make_unique<WideOrder>();
        direct_window = true;
        return can(b,turn,limit,0);
    }
    if (!exact && turn==Attack && limit>=score(29,true) && limit<score(48) &&
        count(b.occupied)<=6 && nonpawn_count(b.hand[Attack])>=5 &&
        !history.restricted() && rules!=Rules::Legal) {
        bool fits = false;
        if (try_nodes(350'000,[&] {
            Board copy = b;
            fits = can(copy,turn,limit,0);
        })) return fits;
        if (sparse_upper(b,limit)) return true;
    }
    if (limit>=96) {
        archive.enabled = true;
        Value proof = initial_proof(b,turn,true);
        archive.enabled = false;
        if (proof.nomate()) return false;
        if (proof.mate()) {
            if (!exact && score(proof.len,proof.hand!=b.hand[Attack])<=limit) return true;
            // A long strategy can contain many clusters of pointless
            // interpositions. Reuse it even if their total cost is more
            // than 32 plies, provided the query spans at least half of it.
            const int plies = length(limit);
            if (proof.len<=plies+std::max(32,plies)) {
                int value = refine_proof(b,turn,proof,exact ? -2 : limit,RefinementLevels);
                if (exact) *exact = value;
                return value<=limit;
            }
        }
    }
    // When most material is still on the board, disproving a short
    // mate can cost much less than finding a long one. In endings with
    // pieces to spend, try forcing checks first. Keep the usual probes
    // with a fixed prefix, where they can also explain a forced return.
    const int target = round_limit(limit,turn);
    const bool crowded = count(b.occupied)>=30;
    const bool direct = crowded ? limit<score(48) : target<=score(b.hand[Attack] ? 28 : 32);
    if (direct && !short_chase(target) && rules!=Rules::Legal && !history.restricted() &&
        !history.watch) {
        if (!crowded && b.hand[Attack]) {
            auto v = scout(b,turn,0,CheckScout,Inf);
            if (v.nomate()) return false;
            if (!exact && v.mate() && score(v.len,v.hand!=b.hand[Attack])<=target) return true;
            // Even when the proof is too long, other checks may have
            // inexpensive escapes. Share one allowance across them so
            // that a wide position still gets to the bounded search.
            if (v.mate()) probe_nodes = 2*CheckScout;
        }
        direct_window = true;
    }
    bool fits = can(b,turn,limit,0);
    direct_window = false;
    probe_nodes = 0;
    if (!fits) return false;
    if (exact) *exact = optimal(b,turn,limit);
    return true;
}

// At a known exact value an attacking move must attain the upper bound.
// A defending move must refute a score one unit smaller. These tests also
// handle ties involving leftover material, without walking an unstable TT PV.
Move Solver::Impl::principal(Board& b, Side turn, int exact, int ply, std::uint16_t prefer) {
    if (exact <= 0) return {};
    budget.visit(ply,&b);
    auto& list = frame(ply).moves();
    window_moves(b,turn,list,ply);
    // A positive exact score requires an effective move. With just
    // one legal choice the child score is already determined.
    if (list.size==1) return list.moves[0];
    prefer_move(list,prefer ? prefer : hint(b,turn),turn == Defend);
    if (turn == Defend && rules != Rules::Legal) order_blocks(list,b);
    if (turn == Attack) {
        for (Move m : list) {
            auto active = budget.trial(b,m);
            b.play(turn,m);
            bool yes = can(b,Defend,exact-2,ply+1);
            b.undo(turn,m);
            if (yes) return m;
        }
    } else {
        Bits ignored = 0;
        int base_low = ending(b);
        for (Move m : list) {
            bool moving = rules!=Rules::Legal && b.lone_interposition(m);
            if (!m.is_drop() && !moving) base_low = 3;
            if (ignored & bit(m.to())) continue;
            auto active = budget.trial(b,m);
            b.play(turn,m);
            bool shorter = can(b,Attack,exact-3,ply+1);
            b.undo(turn,m);
            if (shorter) continue;
            if (moving && board_block_futile(b,m,exact,ply)) continue;
            if (m.is_drop() && rules != Rules::Legal &&
                blocks_are_futile(b,list,m,base_low,exact-1,ply)) {
                ignored |= bit(m.to());
                continue;
            }
            if (m.is_drop() && rules!=Rules::Legal &&
                short_recapture(b,list,m,base_low,exact-1,exact-1,ply)) continue;
            return m;
        }
    }
    throw Stop{"no principal move"};
}

void Solver::Impl::exact_line(Board b, Side turn, int value, Result& result,
                              std::span<const Move> verified) {
    assert(verified.size()<=std::size_t(length(value)));
    std::vector<Move> line;
    const bool root = budget.observer && !b.search_ply && !replaying;
    struct Restore {
        Budget& budget;
        const std::vector<Move>* old;
        ~Restore() { budget.candidate = old; }
    } restore{budget,budget.candidate};
    if (root) budget.candidate = &line;
    for (int v = value; v > 0; v -= 2) {
        if (root) budget.mark("principal",int(line.size())+1);
        Move m = line.size()<verified.size() ? verified[line.size()] : principal(b,turn,v,0);
        line.push_back(m);
        b.play(turn,m);
        turn = other(turn);
    }
    if (turn != Defend || int(line.size()) != length(value) ||
        ending(b) != value-2*int(line.size()) || !can(b,turn,ending(b),0))
        throw Stop{"inconsistent terminal score"};
    result.pv = std::move(line);
    result.length = length(value);
    result.surplus = value%2 != 0;
}

// One side of each minimax equality is known from the exact parent score.
// Retain every check attaining it, or every effective reply resisting a
// strictly better score. An ignored drop may actually last *longer*.
std::vector<Move> Solver::Impl::optimal_moves(Board& pos, Side turn, int value, Move confirmed) {
    std::vector<Move> result;
    if (value<=0) return result;
    auto& list = frame(0).moves();
    window_moves(pos,turn,list);
    if (direct_window && turn==Defend && rules!=Rules::Legal) order_blocks(list,pos);
    std::vector<Move> moves(list.begin(),list.end());
    // In a long reordering even a forced pawn capture can take a
    // fresh lower-bound proof back through the entire composition.
    if (moves.size()==1) return moves;
    const bool on_line = confirmed && !history.restricted();
    Bits ignored = 0, tried = 0;
    for (Move m : moves) {
        // A successfully verified line supplies one exact defence.
        // Longer comparisons can have displaced its bounds by now.
        if (m==confirmed) {
            result.push_back(m);
            continue;
        }
        auto active = budget.trial(pos,m);
        // An effective earlier reply already attains the exact score.
        // A nearer drop also qualifies. A drop on this same square
        // cannot serve as evidence about its own futility.
        const bool long_drop = turn==Defend && m.is_drop() && value>=score(32);
        if (long_drop && !result.empty() && rules!=Rules::Legal &&
            (on_line || history.verified || (!retraced.empty() && history.end<0)) &&
            (!result.front().is_drop() ? !pos.lone_interposition(result.front()) :
             distance(pos.king[Defend],result.front().to())<distance(pos.king[Defend],m.to()))) {
            const Bits square = bit(m.to());
            if (ignored & square) continue;
            bool free = neutral(pos,m,value,0,nullptr,true);
            // The free capture can rejoin the line one move pair
            // later, for example after another, closer interposition.
            // Check the whole virtual position once per square. On
            // interruption we must still test the actual defence.
            if (!free && on_line && !(tried & square) && !joint && !history.watch &&
                !direct_window && retraced.empty()) {
                tried |= square;
                Board trial = pos;
                struct Restore {
                    bool& direct;
                    ~Restore() { direct = false; }
                } restore{direct_window};
                direct_window = true;
                try_nodes(16'384,[&] { free = neutral(trial,m,value,0); });
            }
            if (free) {
                ignored |= square;
                continue;
            }
        }
        pos.play(turn,m);
        // A previous strategy can leave the bounds of all the replies
        // in the table even when the common parent's entry was evicted.
        // Read those bounds before spending a full scout on a long tie.
        bool optimal = false;
        bool compared = false;
        // While listing ties on a proven line, try the bounds from
        // minimisation before starting a new proof for each real drop.
        const bool probe_drop = on_line && long_drop;
        if (!history.restricted() && !direct_window && !joint &&
            (probe_drop || (history.verified && value>=score(96)))) {
            Board trial = pos;
            struct Restore {
                bool& direct;
                ~Restore() { direct = false; }
            } restore{direct_window};
            direct_window = true;
            compared = try_nodes(probe_drop ? 8'000 : 80'000,[&] {
                optimal = turn == Attack ? can(trial,Defend,value-2,0)
                                         : !can(trial,Attack,value-3,0);
            });
        }
        // On a nearly bare board there can be many ways to reach
        // a short mate with surplus. Use the same independent upper
        // bound trials as within() before proving a second long tie.
        if (!compared && turn==Defend && value-3>=score(29,true) && value-3<score(48) &&
            !direct_window && !joint && !history.restricted() && !history.watch &&
            rules!=Rules::Legal && count(pos.occupied)<=6 &&
            nonpawn_count(pos.hand[Attack])>=5) {
            optimal = !root_window(pos,Attack,value-3);
            compared = true;
        }
        if (!compared) {
            if (turn==Attack) optimal = can(pos,Defend,value-2,0);
            // A different capture can change the order of whole
            // circuits. Refine its own proof as in line verification.
            else if (on_line) optimal = resists(pos,m,value-3);
            else optimal = !can(pos,Attack,value-3,0);
        }
        pos.undo(turn,m);
        if (optimal && !(turn == Defend && futile(pos,m,value)))
            result.push_back(m);
    }
    return result;
}

bool Solver::Impl::futile(Board& b, Move drop, int upper) {
    bool whole_square;
    return futile(b,drop,upper,whole_square);
}

bool Solver::Impl::futile(Board& b, Move drop, int upper, bool& whole_square) {
    whole_square = false;
    if (rules == Rules::Legal) return false;
    if (!drop.is_drop())
        return b.lone_interposition(drop) && board_block_futile(b,drop,upper,0);
    if (!retraced.empty() && (retraced_squares(b) & bit(drop.to()))) return true;
    auto& moves = frame(0).moves();
    window_moves(b,Defend,moves);
    int low = order_blocks(moves,b) ? 3 : ending(b);
    if (blocks_are_futile(b,moves,drop,low,upper,0)) {
        whole_square = true;
        return true;
    }
    if (upper<score(4,true) || distance(b.king[Defend],drop.to())!=1) return false;
    b.play(Defend,drop);
    bool fits = can(b,Attack,upper-2,1);
    bool tied = fits && upper%2 && !can(b,Attack,upper-3,1);
    b.undo(Defend,drop);
    return (!fits || tied) && short_recapture(b,moves,drop,low,upper,upper-int(tied),0);
}

// Report only exceptions on the final line, including a possible
// interposition after the last check. A different winning capture is
// immaterial when the original slider can already neutralise the block.
void Solver::Impl::explain_blocks(Board b, Side turn, int limit, Analysis& answer) {
    assert(rules==Rules::Thematic);
    history.reset();
    const int n = answer.line.length;
    const auto& line = answer.line.pv;
    for (int i=0; i<=n; ++i,turn=other(turn)) {
        if (turn==Defend && n-i<=limit) {
            MoveList moves;
            window_moves(b,Defend,moves);
            const int low = order_blocks(moves,b) ? 3 : ending(b);
            const int high = score(n-i,answer.line.surplus);
            const Bits checker = b.checkers(Defend);
            Bits seen = 0;
            for (Move d : moves) {
                if (i<n && d==line[i]) continue;
                if (d.is_drop()) {
                    if (seen & bit(d.to())) continue;
                    seen |= bit(d.to());
                    if (i<n && line[i].is_drop() && d.to()==line[i].to()) continue;
                } else if (!b.lone_interposition(d)) continue;
                Board after = b;
                after.play(Defend,d);
                Bits others = after.attackers(d.to(),Attack) & ~checker;
                if (!others) continue;
                budget.mark("thematic_block",i+1,{},d);
                // A proved king flight already attains the full score
                // before any drops are considered. No need to bisect
                // the resistance again for each possible capture.
                const bool flight = answer.exact && i<n && !line[i].is_drop() &&
                                    line[i].from()==b.king[Defend] && !history.restricted() &&
                                    !history.watch && retraced.empty();
                auto works = [&](BlockTake& take) {
                    return d.is_drop() ? blocks_are_futile(b,moves,d,flight ? high : low,high,0,&take)
                                       : board_block_futile(b,d,high,0,&take);
                };
                BlockTake own{checker}, other_piece{others};
                if (!works(other_piece) || works(own)) continue;
                for (Move m : moves) {
                    if (m!=d && !(d.is_drop() && m.is_drop() && m.to()==d.to())) continue;
                    if (m.is_drop() && high>=score(4,true) &&
                        short_recapture(b,moves,m,low,high,high,0)) continue;
                    answer.accepted.push_back({Finding::OtherCapture,i+1,m,-1,{other_piece.move}});
                }
            }
        }
        if (i<n) b.play(turn,line[i]);
    }
}
}  // namespace tsume
