#include "engine.hpp"
#include <cmath>

namespace tsume {
using namespace search;
namespace {

// Multiple knight checks can keep a chase going even on a partly open
// board. Let more interpositions compete before committing to a flight.
// Retain the separate ordering for a large reserve of non-pawns.
bool knight_checks(const Board& b) {
    return number(b.hand[Attack],Knight)>=2 && nonpawn_count(b.hand[Attack])<5 &&
           count(b.occupied)>=20;
}

Hand max_for_checks(const Board& b) {
    Hand h = b.hand[Attack] + b.hand[Defend];
    for (int p = Pawn; p <= Rook; ++p)
        if (!(b.hand[Attack] & field(p))) h &= ~field(p);
    return h;
}

// After an interposition, extra captures in the return test depend on
// the square just occupied. These attacking nodes are not interchangeable
// with ordinary ones, even if board and hands are identical.
constexpr Key after_block(int square) {
    return (square+1) * 0x65ab422be171fd1bULL;
}

// Several expensive checks can have almost equal proof numbers even
// while df-pn spends millions of nodes below a single one. First return
// to their common parent. If the ordinary choice still wins, let a
// competing check run with its own thresholds for one bounded descent.
struct CheckTrials {
    static constexpr int limit = 16;
    int turns = 0, used = 0;
    int tried[limit];

    bool select(const Item* items, int n, PN best, PN thp, int& choice,
                std::uint64_t now, CheckSlice& next) {
        int possible = 0, candidate = -1;
        for (int i=0; i<n; ++i) {
            const auto& v = items[i].val;
            if (v.solved() || v.pn>=thp || 5ull*v.pn>9ull*best || v.dn<128) continue;
            ++possible;
            if (std::find(tried,tried+used,i)!=tried+used) continue;
            if (candidate<0 || v.pn<items[candidate].val.pn ||
                (v.pn==items[candidate].val.pn && v.dn>items[candidate].val.dn))
                candidate = i;
        }
        if (possible<(turns ? 1 : 3)) return false;
        if (candidate<0) used = 0;
        if (turns && candidate>=0 && candidate!=choice) {
            choice = candidate;
            next = {now+56'000'000,true};
            return true;
        }
        // Increase the normal allowance every two returns. A parent
        // slice still applies unless the check has its own trial.
        std::uint64_t work = std::uint64_t(2'000'000) << (turns/2);
        next.until = std::min(next.until,now+work);
        return false;
    }
};

template<Side S, bool AllowVirtual>
Value one_child(const Board& b, const Item& child, int ply) {
    Move m = child.move;
    Value v = child.val;
    v.best = m.code;
    if constexpr (S == Attack) {
        if (!AllowVirtual || !(m.code & VirtualCapture))
            v.hand = required_before(v.hand,m);
        if (v.len < 65534) ++v.len;
        assert(covers(b.hand[Attack],v.hand));
    } else {
        Hand pool = b.hand[Attack]+b.hand[Defend];
        if (m.is_drop()) pool -= unit(m.before);
        v.hand = hand_min(pool,v.hand);
        v.discharge(ply);
        assert(covers(v.hand,b.hand[Attack]));
    }
    return v;
}

template<Side S, bool AllowVirtual>
Value all_children(const Board& b, const Item* children, int count, int ply) {
    if constexpr (S == Attack) {
        Value r = Value::lose(max_for_checks(b));
        for (int i = 0; i < count; ++i) {
            const Item& c = children[i];
            Hand needed = AllowVirtual && (c.move.code & VirtualCapture)
                          ? c.val.hand : required_before(c.val.hand,c.move);
            r.hand = hand_min(r.hand,needed);
            r.depend(c.val);
            r.len |= c.val.len;  // every refuted check is required
        }
        r.discharge(ply);
        assert(covers(r.hand,b.hand[Attack]));
        return r;
    } else {
        Value r = Value::win(need_for_blocks(b));
        for (int i = 0; i < count; ++i) {
            const Item& c = children[i];
            r.hand = hand_max(r.hand,c.val.hand);
            r.hi = std::max(r.hi,c.val.hi);
            if (c.val.len >= r.len || !r.best) {
                r.len = std::uint16_t(std::min(int(c.val.len)+1,65534));
                r.best = c.move.code;
            }
        }
        assert(covers(b.hand[Attack],r.hand));
        return r;
    }
}

inline PN widen(PN second) { return second + (second >> 2) + 1; }
}  // namespace

// Most fresh children miss both the path and the table. When there is a
// single match, no history restriction and no possible repetition, the
// whole lookup usually fits here. Keep conditional and multiple matches
// in probe(), which checks ancestry and selects the shortest usable win.
[[gnu::always_inline]] inline Value Solver::Impl::probe_child(Key key, Hand h, int ply, PN pn,
                                                            Move candidate, bool restricted) {
    if (restricted || path.possible(key)) {
        if (restricted && history.prefix_probe()) patterns.path[ply-1] = candidate;
        return probe(key,h,ply,pn,1);
    }
    if (!table.possible(key)) return Value::estimate(pn,1,h);
    const auto& bucket = table.get(key);
    unsigned mask = bucket.matches(key);
    if (!mask) return Value::estimate(pn,1,h);
    if (!std::has_single_bit(mask)) return probe(key,h,ply,pn,1);
    auto e = bucket.read(std::countr_zero(mask));
    if (e.empty()) return Value::estimate(pn,1,h);
    if (e.type()==Slot::Conditional) return probe(key,h,ply,pn,1);
    if (e.type()==Slot::Open) {
        if (e.hand()!=h) return Value::estimate(pn,1,h);
    } else {
        if (e.type()==Slot::Win ? !covers(h,e.hand()) : !covers(e.hand(),h))
            return Value::estimate(pn,1,h);
    }
    return e.read();
}

Value Solver::Impl::probe(Key key, Hand h, int ply, PN pn, PN dn) {
    if (history.prefix_probe()) {
        Key original = key^history.salt;
        if (history.top[original&8191]) {
            auto v = joint->rejoin(history,original,h,{patterns.path,std::size_t(ply)});
            if (v.nomate()) return v;
        }
    } else if (history.banned(key,h)) {
        auto v = Value::lose(h);
        v.len = 1;
        return v;
    } else if (history.verified && history.end>=0) {
        // In this private verification table we need a tsume upper
        // bound. This shortcut is never used to reconstruct a physical
        // proof or to decide a branch of an unfinished line.
        int suffix = history.suffix(key,h);
        if (suffix>=0) return Value::win(h,suffix,0);
    }
    int rep = path.repeat(key,h,history.exact_only());
    if (rep >= 0) {
        Value v = Value::lose(path.data[rep].hand);
        v.lo = v.hi = std::uint16_t(rep);
        return v;
    }
    Value v = Value::estimate(pn,dn,h);
    const auto& bucket = table.get(key);
    for (unsigned matches=bucket.matches(key); matches; matches &= matches-1) {
        auto e = bucket.read(std::countr_zero(matches));
        if (e.empty()) break;
        if (e.type()==Slot::Open && e.hand()!=h) continue;
        auto u = e.read();
        if (!u.solved()) {
            if (u.hand == h && !v.solved()) {
                v = u;
            }
            continue;
        }
        // A forbidden position includes both hands. A loss independent
        // of that restriction still covers weaker attacking material.
        // A win disjoint from all forbidden boards covers stronger hands.
        if (history.exact_only() && u.hand!=h && !u.independent_loss() &&
            !(u.mate() && !u.hi && transfer_prefix_wins())) continue;
        if (u.mate() ? covers(h,u.hand) : covers(u.hand,h)) {
            if (u.conditional() && (u.hi >= ply || path.data[u.hi].id != e.anchor())) continue;
            if (u.nomate()) return u;
            if (!v.mate() || u.len < v.len) v = u;
        }
    }
    if (history.salt && !v.solved()) {
        // An unrestricted refutation remains valid for the restricted
        // attacker. After a virtual capture the attacker has one piece
        // less, so an ordinary disproof also covers that option.
        Key original = key ^ history.salt;
        const auto& plain = table.get(original);
        for (unsigned hits=plain.matches(original); hits; hits &= hits-1) {
            auto e = plain.read(std::countr_zero(hits));
            if (e.type()!=Slot::Loss || e.length() || !covers(e.hand(),h)) continue;
            return e.read();
        }
    }
    return v;
}

void Solver::Impl::save(Key key, const Value& v, int ply, std::uint64_t effort) {
    Bucket& bucket = table.writable(key);
    int target = -1;
    unsigned worst = ~0u;
    for (int i=0; i<4; ++i) {
        Slot e = bucket.read(i);
        if (e.empty()) { target=i; ++table.used; break; }
        if (e.matches(key) && v.hand == e.hand()) {
            if (e.type()==Slot::Open || e.type()==Slot::Conditional ||
                (v.solved() && !v.conditional())) {
                if (e.type()==Slot::Win && v.mate() && e.length()<v.len) return;
                target = i;
                break;
            }
            if (!v.solved()) return;
        }
        unsigned priority;
        if (e.type()==Slot::Conditional) {
            bool live = e.highest()<ply && path.data[e.highest()].id==e.anchor();
            priority = live ? 200 : 0;
        } else priority = e.priority();
        if (priority < worst) { worst = priority; target = i; }
    }
    assert(target>=0);
    Slot old = bucket.read(target);
    if (archive.enabled && old.type()==Slot::Win)
        archive.store(old.key_with_index(key),old.read());
    auto weight = v.conditional() ? path.data[v.hi].id :
                  std::uint32_t(std::min<std::uint64_t>(effort,1u<<30));
    bucket.put(target,Slot::make(key,v,weight));
}

// Count the largest subtree once. Bound how much each sibling contributes
// to avoid counting the full cost of a common continuation many times.
template<Side S, Solver::Impl::Pass P>
Value Solver::Impl::dfpn(Board& b, int ply, PN thp, PN thd, int prior, Slice<P> slice) {
    constexpr bool rivals = P==Pass::Rivals;
    constexpr bool tactical = P==Pass::Tactical || rivals;
    constexpr bool direct = P==Pass::Direct || tactical;
    constexpr bool AllowVirtual = P==Pass::Virtual;
    const auto mode = tactical ? Strategy::Retry : direct ? Strategy::Solve : strategy;
    const auto width = P==Pass::Direct ? 1 : reply_width;
    const bool no_prefix = direct || history.end<0;
    const bool restricted = !direct && history.restricted();
    const int depth = direct ? ply : ply+frame_offset;
    constexpr bool attacking = S == Attack;
    constexpr Side them = other(S);
    const auto start = budget.stats.nodes;
    if constexpr (!AllowVirtual) {
        if (trace && (ply>=sample_depth || !(start&8191))) [[unlikely]] observe_cycle(ply);
    }
    budget.visit(depth,&b);
    if (((start-budget.origin.nodes) & 4095) == 0 &&
        table.used > 3*table.mask && table.mask+1 < table.capacity)
        table.grow();
    auto key = position_key(b.key,S);
    const auto h = b.hand[Attack];
    Frame& f = frame(depth);
    const bool ending = patterns.dense && count(b.occupied) <= 18;
    const bool dense = patterns.dense && !ending;
    const auto king = b.king[Defend];
    const bool crowded = dense && number(b.hand[Defend],Pawn) < 10;
    // An escape scout is usually disproving *all* checks in a side line.
    // Distinguishing a collection of hard checks from one expensive check
    // helps it select the defence. Only unresolved priorities are affected.
    const bool saw = mode==Strategy::HorseSaw;
    const bool retry = mode==Strategy::Retry || saw;
    const bool predict = mode==Strategy::Solve || mode==Strategy::Window;
    const bool short_escape = mode==Strategy::ShortEscape;
    const bool custom_cap = (tactical && strategy==Strategy::Tactical) ||
                            mode==Strategy::Escape || short_escape;
    const PN cap = custom_cap ? escape_cap :
                   mode==Strategy::Open ? (attacking ? 2 : 8) :
                   saw ? 4 : (retry || crowded) ? 8 : 1;
    // An escape found after the same check, reply and check can also
    // refute a neighbouring variation. The board and path can differ,
    // so use the move for ordering only and verify it here from scratch.
    // A zero-claim group tests a projected line for an outright escape.
    // Reordering these tests can delay solving the projected suffix.
    constexpr auto source = attacking ? Patterns::Main : Patterns::Reply;
    const bool escaping = !attacking && mode==Strategy::Escape && escape_cap>=512 && width==3 &&
                          (joint ? joint->full>0 : history.end>=0);
    const auto signature = attacking && mode==Strategy::Solve ? patterns.signature(b,ply) :
                           escaping ? patterns.response(king,h,ply) : 0;
    const auto recent = attacking && no_prefix && predict
                        ? patterns.recent(king,ply,ending) : 0;
    // Overlap both pattern lookups with move generation and mate-in-one.
    patterns.prefetch(signature,source);
    patterns.prefetch(recent,Patterns::Local);
    Bits controlled = 0;
    if constexpr (attacking) {
        if constexpr (direct) b.generate(S,generated);
        else generate(b,S,generated);
        if constexpr (AllowVirtual) {
            if (ply && patterns.path[ply-1].is_drop()) {
                int to = patterns.path[ply-1].to();
                key ^= after_block(to);
                // Give the attacker both the real capture and the option
                // of handing the piece back. Even a pure discovered check
                // is allowed here: this search only certifies failures.
                int ordinary = generated.size;
                for (int i=0; i<ordinary; ++i) {
                    Move m = generated.moves[i];
                    if (m.to()!=to) continue;
                    m.code |= VirtualCapture;
                    generated.add(m);
                }
            }
        }
    } else {
        generated.size = 0;
        controlled = b.evasions(generated);
        if constexpr (!direct) {
            if (history.watch) history.inspect_moves(b,S,generated);
            if (AllowVirtual || history.prefix_probe()) filter_retraces(b,generated,ply);
        }
    }
    const int n = generated.size;
    int favorite = -1, local = -1, recapture = -1;
    if constexpr (!attacking) {
        if ((dense || !predict) && n > 1 && generated.moves[n-1].is_drop()) {
            // Check the nearest block of each type first.
            auto end = generated.end();
            while (end > generated.begin() && end[-1].is_drop()) {
                auto begin = end-1;
                while (begin > generated.begin() && begin[-1].from() == begin->from()) --begin;
                if (begin->to() < king) std::reverse(begin,end);
                end = begin;
            }
        }
    }
    // Issue all child reads before the mate-in-one test. These hints
    // are never dereferenced across an expansion of the table.
    for (int i=0; i<n; ++i) {
        Move m = generated.moves[i];
        auto k = position_key(b.key_after(S,m),them);
        if (AllowVirtual && !attacking && m.is_drop()) k ^= after_block(m.to());
        child_keys[i] = k;
        __builtin_prefetch(&table.get(k),0,1);
    }
    auto* items = f.children(n);
    Value r;
    Bits flights = 0;
    if constexpr (attacking) {
        if (n > 1 && prior<0) {
            // A supplied set of forbidden positions can include the
            // mate itself. In that case try the other checks normally.
            Move m = b.mate_one(generated,tactical ? &flights : nullptr);
            if (m && (!restricted || history.prefix_probe() ||
                      !history.banned(position_key(b.key_after(S,m),Defend),b.hand_after(S,m)))) {
                b.play(S,m);
                r = Value::win(required_before(need_for_blocks(b),m),1,m.code);
                if (restricted) {
                    if (!transfer_prefix_wins()) r.hand = h;
                    else if (history.prefix_board(key) || history.prefix_board(position_key(b.key,Defend))) {
                        r.hi = 1;
                        r.hand = h;
                    }
                }
                b.undo(S,m);
                save(key,r,ply,1);
                return r;
            }
        }
    }
    // A fresh retry or a projected line starts without observations of
    // king moves. Measure the sample from the same origin as table growth.
    const bool resample = rivals || (mode==Strategy::Escape && budget.stats.wide_retry) ||
                          budget.stats.cycle_hint>0;
    const int phase = patterns.merges.mode(resample ? start-budget.origin.nodes : start);
    const bool watch = phase!=KingMerges::Off && no_prefix;
    // In an early pass through a crowded problem the board can open
    // abruptly. Spend a little more on extending checks and less on
    // individual defences until we have sampled enough king moves.
    const bool rush = ending && watch && phase==KingMerges::Sampling && mode==Strategy::Solve;
    bool joined = !attacking && prior==phase+1;
    [[maybe_unused]] CheckTrials trials;
    path.push(ply,key,h,table);
    const bool trained = attacking ? patterns.dirty : patterns.replies_dirty;
    const auto hint = (!attacking || n>1) && signature && trained ? patterns.predict(signature,source) : 0;
    const auto fallback = n>1 && recent && patterns.dirty ? patterns.predict(recent,Patterns::Local) : 0;
    for (int i = 0; i < n; ++i) {
        Move m = generated.moves[i];
        Key k = child_keys[i];
        Hand new_h = attacking && !(AllowVirtual && (m.code & VirtualCapture))
                     ? b.hand_after(S,m) : h;
        int dist = distance(m.to(),b.king[Defend]);
        int order = attacking ? (m.capture ? 20 : 0) + (m.promotes() ? 4 : 0) - dist :
                              (m.capture ? 20 : 0) + (m.before == King ? 8 : 0) - m.is_drop();
        PN initial = attacking && m.after()!=Knight ? std::max(1,dist) : 1;
        if (attacking && short_escape) {
            // In side lines with several sliders in reserve, favour
            // supported checks near the king over speculative sacrifices.
            // Only the initial estimate changes. All checks must fail
            // before this attacking position is disproved.
            initial = 1 + 5*(dist-1);
            if (m.is_drop() && dist==1 && !b.attackers(m.to(),Attack)) initial += 4;
        }
        Value child = probe_child(k,new_h,ply+1,initial,m,restricted);
        if constexpr (tactical && attacking) {
            if (!child.best && !child.solved()) {
                if (!m.capture && dist==1) {
                    // The king and checker vacate their old squares on
                    // a king capture. A sacrifice is still a candidate.
                    Bits from = m.is_drop() ? 0 : bit(m.from());
                    Bits occupied = b.occupied ^ bit(king) ^ from;
                    if (!(b.attackers(m.to(),Attack,occupied) & ~from))
                        child.pn += width>1 ? 3 : weigh_flights ? 4 : 2;
                }
                if (weigh_flights && flights) {
                    // On a crowded board give credit only for the moving
                    // piece's reach. With more open files also consider
                    // discovered attacks. Neither estimate prunes a move.
                    Bits left = width>1 ? flights & ~table::range[m.after()][m.to()]
                                        : Board::uncovered(flights,m);
                    child.pn = std::min<PN>(20,child.pn + 2*count(left));
                }
            }
        }
        if constexpr (!attacking) {
            if ((retry || (!dense && no_prefix && predict)) &&
                m.before == King && !child.best && !child.solved())
                child.pn = std::max(1,(retry || ending ? 1 : 2)*b.flight_count(m.to(),controlled));
            if (signature && m.code==hint && !child.best && !child.solved()) {
                favorite = i;
                order += 100;
            }
        }
        items[i] = {m,child,order};
        if (attacking && n > 1 && !child.solved()) {
            // A single step can continue the staircase even far from
            // the king. Only change the ordering among alternative
            // checks, keeping estimates for forced moves intact.
            if (saw && m.before==Horse && distance(m.from(),m.to())==1 && !child.best)
                items[i].val.pn = 1;
            if (m.code == hint) favorite = i;
            if (m.code == fallback) local = i;
            if (rush && ply && m.capture &&
                (m.before==Lance || m.before==Bishop || m.before==Rook || m.before>=Horse)) {
                Move last = patterns.path[ply-1];
                if ((last.is_drop() || last.interposes()) && last.to()==m.to() &&
                    (recapture<0 || order>items[recapture].order)) recapture = i;
            }
        }
        if (attacking ? items[i].val.mate() : items[i].val.nomate()) {
            r = one_child<S,AllowVirtual>(b,items[i],ply);
            goto done;
        }
    }

    for (;;) {
        PN best = Inf, second = Inf, largest = 0, active = 0;
        int choice = -1, priority = -100000;
        PN progress = 0, capped = 0;
        // Try to replay a previous winning line. A cheap, unresolved hint
        // gets a chance first, then all the other checks compete as usual.
        const bool use_local = local >= 0 && (favorite < 0 || items[favorite].val.solved());
        int selected = use_local ? local : favorite;
        PN replay_limit = use_local ? (dense ? 7 : 5) : (ending ? 6 : dense ? 1 : 2);
        // Give one fresh checking capture by a slider the first try.
        if (attacking && recapture>=0 && !items[recapture].val.best) {
            selected = recapture;
            replay_limit = 8;
        }
        if (!attacking && favorite>=0 && items[favorite].val.dn==1 && items[favorite].val.pn) {
            // Give one fresh reply a disproof threshold of at most
            // widen(12) = 16. Open the normal set of replies on return.
            choice = favorite;
            favorite = -1;
            best = 1;
            second = 12;
            largest = items[choice].val.pn;
            capped = std::min(largest,cap);
            active = 1;
        } else if (attacking && selected >= 0 && items[selected].val.pn <= replay_limit) {
            choice = selected;
            best = items[choice].val.pn;
            largest = items[choice].val.dn;
            capped = std::min(largest,cap);
            active = 1;
        } else for (int i = 0; i < n; ++i) {
            const Item& item = items[i];
            PN p = attacking ? item.val.pn : item.val.dn;
            PN d = attacking ? item.val.dn : item.val.pn;
            if (!d) continue;
            // Usually expose one interposition at a time. If a single
            // normal reply remains, finish it first in the main search.
            // A proof of mate still has to cover every legal drop.
            if (!attacking && item.move.is_drop() && active == 1 &&
                no_prefix && mode==Strategy::Solve) break;
            ++active;
            largest = std::max(largest,d);
            capped += std::min(d,cap);
            if (p < best || (p == best && (d > progress ||
                (d == progress && item.order > priority)))) {
                progress = d;
                second = best;
                best = p;
                priority = item.order;
                choice = i;
            } else second = std::min(p,second);
            if (!attacking && item.move.is_drop() && active>=width) break;
        }
        if (!active) {
            r = all_children<S,AllowVirtual>(b,items,n,ply);
            break;
        }
        PN penalty = capped-std::min(largest,cap);
        if (!attacking && watch && n==2 && active==2) {
            // When both projected lines reach the same diagram, charge
            // their maximum only. Both moves still need separate proofs.
            if (!joined) joined = patterns.merges.observe(items[0].move,items[0].val,
                                                        items[1].move,items[1].val,phase);
            if (joined && phase==KingMerges::Live) penalty = 0;
        }
        PN combined = std::min(Inf-1,largest+penalty);
        PN pn = attacking ? best : combined, dn = attacking ? combined : best;
        // On a scheduled return, back up every estimate normally. In
        // particular a time slice ending supplies no proof or disproof.
        bool scheduled = false;
        if constexpr (rivals) scheduled = budget.stats.nodes>=slice.until;
        if (pn >= thp || dn >= thd || scheduled) {
            r = Value::estimate(pn,dn,h);
            r.best = items[choice].move.code;
            if (attacking && watch)
                r.len = KingMerges::reply(king,items[choice].val.best,phase);
            if (!attacking && joined) r.len = phase+1;
            break;
        }
        assert(choice >= 0);
        // The root's table entry can be stale until the whole call returns.
        if (!ply) [[unlikely]] budget.progress.root_min = std::min(pn,dn);
        PN next = rush ? second+(attacking ? 2*second : second)/5+1 : widen(second);
        PN min_threshold = std::min(attacking ? thp : thd,next);
        PN max_threshold = attacking ? thd : thp;
        if (max_threshold != Inf) max_threshold -= penalty;
        auto child = slice;
        if constexpr (rivals && attacking) {
            // Shallow checks are already revisited on frequent returns
            // to the root. Wait for competing lines deep in a chase.
            if (!slice.trial && ply>=24 && active>=2 && best>=64 && trials.turns<trials.limit &&
                trials.select(items,n,best,thp,choice,budget.stats.nodes,child)) {
                min_threshold = max_threshold = Inf;
            }
        }
        Item& item = items[choice];
        patterns.path[ply] = item.move;
        b.play(S,item.move);
        if (AllowVirtual && attacking && (item.move.code & VirtualCapture))
            b.give_back(raw(item.move.capture));
        item.val = dfpn<them,P>(b,ply+1,attacking ? min_threshold : max_threshold,
                                                  attacking ? max_threshold : min_threshold,
                                                  item.val.best ? item.val.len : -1,child);
        if (AllowVirtual && attacking && (item.move.code & VirtualCapture))
            b.reclaim(raw(item.move.capture));
        b.undo(S,item.move);
        if constexpr (rivals && attacking) {
            if (child.until<slice.until && budget.stats.nodes>=child.until && !item.val.solved()) {
                ++trials.turns;
                trials.tried[trials.used++] = choice;
            }
        }
        if constexpr (!attacking) {
            if (!restricted && item.val.mate() && item.move.is_drop() && (item.val.best & 127) == item.move.to()) {
                // An immediate checking capture without its new hand piece
                // works for any legal drop on this square. Test the stronger
                // position with the original hands before sharing the proof.
                int src = (item.val.best >> 7) & 127;
                Move take(src,item.move.to(),b.at(src),0,item.val.best & (1<<14));
                auto v = probe(position_key(b.key_after(Attack,take),Defend),h,ply+1);
                if (v.mate()) {
                    for (int j = choice+1; j < n; ++j) {
                        Move drop = items[j].move;
                        if (drop.to() != take.to() || items[j].val.mate()) continue;
                        auto shared = Value::win(v.hand,v.len+1,take.code);
                        items[j].val = shared;
                        save(position_key(b.key_after(Defend,drop),Attack),shared,ply+1,1);
                    }
                }
            }
        }
        if (attacking ? item.val.mate() : item.val.nomate()) {
            r = one_child<S,AllowVirtual>(b,item,ply);
            break;
        }
    }

done:
    if (signature && r.best && (attacking ? r.mate() : r.nomate()))
        patterns.remember(signature,r.best,source);
    if (attacking && recent && r.mate()) patterns.remember(recent,r.best,Patterns::Local);
    if (restricted) {
        // Only publish a disproof if it used neither a banned position
        // nor an outstanding ancestor assumption. No restricted win or
        // estimate can enter the shared table through this path.
        if (r.independent_loss()) key ^= history.salt;
        else if (r.mate() && transfer_prefix_wins()) {
            // Keep the certificate local to this prefix. One chosen
            // attack and every legal reply must avoid its board set.
            // one_child inherits hi; all_children takes its maximum.
            if (r.hi || history.prefix_board(key)) {
                r.hand = h;
                r.hi = 1;
            }
        } else if (!history.prefix_probe() || r.mate()) r.hand = h;
    }
    path.pop(ply);
    save(key,r,ply,budget.stats.nodes-start);
    return r;
}

Value Solver::Impl::raw_value(const Board& b, Side turn) {
    return probe(position_key(b.key,turn),b.hand[Attack],0);
}

// At a selected checking move the children may require very different
// search orders. Give each fresh attacking position its own thresholds
// and measure king mobility there. The parent is still recomputed from
// all legal moves, even if the table evicts some of the child proofs.
Value Solver::Impl::separate(const Board& pos, Side turn) {
    assert(!history.restricted() && !history.watch &&
           !frame_offset);
    auto v = raw_value(pos,turn);
    if (v.solved()) return v;
    if (turn==Defend) {
        MoveList replies;
        pos.generate(Defend,replies);
        for (Move d : replies) {
            Board next = pos;
            next.play(Defend,d);
            if (separate(next,Attack).nomate()) break;
        }
    }
    weigh_flights = pos.side[Attack] && nonpawn_count(pos.hand[Attack])>=2;
    Board b = pos;
    return turn==Attack ? dfpn<Attack,Pass::Tactical>(b,0,Inf,Inf)
                        : dfpn<Defend,Pass::Tactical>(b,0,Inf,Inf);
}

// An unconstrained escape refutes the alternative even if the attacker
// is forbidden to return to earlier positions. On open boards, the
// different replies can have costs many orders of magnitude apart.
// Compare them as separate attack roots. Only transfer a legal reply
// with a finished disproof. A win here says nothing about a dual.
Move Solver::Impl::tactical_escape(Board b, bool direct) {
    const int pieces = nonpawn_count(b.hand[Attack]);
    if (joint || frame_offset || history.watch ||
        count(b.occupied)>=24 || (!direct && pieces<2) ||
        table.maximum*sizeof(Bucket)>(512u<<20))
        return {};
    if (budget.limits.nodes && budget.stats.nodes+50'000'000>budget.limits.nodes)
        return {};
    assert(strategy==Strategy::Solve);

    // Different hands, prefixes and unfinished sibling searches should
    // not affect the pilot. The trial has no prefix and can only supply
    // an unconditional loss. Its table is reset before the next trial.
    auto mb = int(std::min<std::size_t>(64,table.maximum*sizeof(Bucket)>>20));
    auto engine = std::make_unique<Impl>(mb);
    b.key ^= history.salt;
    if (many_drops(b)) {
        engine->start(b,budget.limits);
        TrialBudget charge(budget,engine->budget);
        if (Move d = engine->split_flights(b,80'000'000)) return d;
    }
    if (direct && pieces>=5) {
        // The callers searching a branch have already tried this pass.
        engine->start(b,budget.limits);
        TrialBudget charge(budget,engine->budget);
        // With few pieces on the board two identical checks can lead
        // to very different transfers of material. Try the private
        // prefix table here. It has no entries in its forbidden set,
        // so a completed escape is valid even in the unrestricted game.
        if (count(b.occupied)<=6) {
            engine->history.set(0);
            b.key ^= engine->history.salt;
        }
        auto v = engine->scout(b,Defend,0,Strategy::Escape,WideEscape,Inf);
        b.key ^= engine->history.salt;
        if (v.nomate()) {
            MoveList replies;
            b.generate(Defend,replies);
            return replies.find(v.best);
        }
        if (v.mate()) return {};
    }
    auto trial = [&](Board q, int allowance, PN cap, bool pilot) {
        auto& e = *engine;
        e.start(q,budget.limits);
        TrialBudget charge(budget,e.budget);
        e.weigh_flights = q.side[Attack] && nonpawn_count(q.hand[Attack])>=2;
        if (!pilot || cap==8)
            return e.scout(q,Attack,0,Strategy::Tactical,allowance,pilot ? 512 : Inf,0,1,cap);
        // A single interrupted search can leave the root at (1,1).
        // Keep the last measured ratio as the thresholds grow.
        auto last = Value::estimate(1,1,0);
        for (PN th=32; ; th*=2) {
            int left = allowance-int(e.budget.stats.nodes-budget.stats.nodes);
            if (left<100) break;
            auto v = e.scout(q,Attack,0,Strategy::Tactical,left,th>=65536 ? Inf : th,0,1,cap);
            if (v.pn==1 && v.dn==1) break;
            last = v;
            if (v.solved() || th>=65536) break;
        }
        return last;
    };

    auto choose = [&](auto&& self, const Board& pos, int depth, int horizon) -> Move {
        bool split = depth<horizon;
        struct Candidate { Move move; double merit; };
        std::vector<Candidate> choices;
        MoveList replies;
        pos.generate(Defend,replies);
        const int stock = nonpawn_count(pos.hand[Attack]);
        // Very few men on the board, many in hand. An escape may
        // require a different king flight for every subsequent drop.
        // Every level of this split needs a finished escape against
        // EVERY subsequent legal check. There is no horizon verdict.
        auto refuted = [&](const Board& q, int through) {
            MoveList checks;
            q.generate(Attack,checks);
            for (Move x : checks) {
                Board next = q;
                next.play(Attack,x);
                if (!self(self,next,depth+1,through)) return false;
            }
            return true;
        };
        // A knight can be left behind if the king steps down the
        // same file towards it. Such a flight costs mobility and can
        // rank poorly in a shallow probe. Try it independently first.
        Move tried{};
        if (split && depth==0 && count(pos.occupied)<=4 &&
            (pos.checkers(Defend)&pos.pieces[Attack][Knight])) {
            for (Move m : replies) {
                if (m.before!=King || m.to()!=pos.king[Defend]+9) continue;
                tried = m;
                Board child = pos;
                child.play(Defend,m);
                auto v = trial(child,155'000'000,512,false);
                if (v.nomate() || (!v.mate() && refuted(child,horizon))) return m;
                break;
            }
        }
        // A contact check can drive the king along the last rank.
        // Try continuing the diagonal away from the checker. With
        // many short-range pieces still in hand it may take several
        // successive splits to find a different flight for each drop.
        if (!tried && depth==0 && stock>=7 && count(pos.occupied)<=4 &&
            !number(pos.hand[Attack],Rook) && !number(pos.hand[Attack],Bishop)) {
            int king = pos.king[Defend];
            Bits contact = pos.checkers(Defend) & (pos.pieces[Attack][Silver] |
                                                   pos.pieces[Attack][Gold]);
            if (contact && rank(king)==7 && rank(first(contact))==6 &&
                file(king)!=file(first(contact))) {
                for (Move m : replies) {
                    if (m.before!=King || m.to()!=king*2-first(contact)) continue;
                    tried = m;
                    Board q = pos;
                    q.play(Defend,m);
                    auto v = trial(q,14'000'000,512,false);
                    if (v.nomate() || (!v.mate() && refuted(q,5))) return m;
                    break;
                }
            }
        }
        // On a long ray, testing every kind of block with growing
        // thresholds is costly. A fixed threshold also keeps the
        // estimates for several competing king flights comparable.
        const bool staged = (depth || !split) && stock>=4 && replies.size<=8;
        bool flight = false;
        for (Move m : replies) {
            if (m==tried) continue;
            // Skipping a block can only make this probe inconclusive.
            if (flight && m.is_drop() && replies.size>8) continue;
            Board q = pos;
            q.play(Defend,m);
            auto v = staged ? trial(q,1'216'000,512,true) : trial(q,380'000,8,true);
            if (v.nomate()) return m;
            if (v.mate()) continue;
            flight |= m.before==King;
            double weight = m.capture ? 1.45 : m.before==King ? 1.2 : 1.;
            if (horizon>1 && rank(pos.king[Defend])==8) {
                // The edge restricts both sides. Prefer replies that
                // leave few legal checking moves to disprove.
                MoveList checks;
                q.generate(Attack,checks);
                if (!checks.size) return m;
                weight /= checks.size*std::sqrt(double(checks.size));
            }
            double ratio = v.pn==1 && v.dn==1 ? 0. : double(v.pn)/v.dn;
            choices.push_back({m,ratio*weight});
        }
        std::stable_sort(choices.begin(),choices.end(),[](auto a, auto b) {
            return a.merit>b.merit;
        });
        // Split earlier near the top of a long chase. Pawn checks
        // usually leave a large number of checking drops in reserve,
        // so give their direct disproof more time.
        int effort = !split ? 830 : horizon==1 ? 155 :
                     (pos.checkers(Defend)&pos.pieces[Attack][Pawn]) ? 775 :
                     depth>=4 ? 121 : depth==3 ? 70 : 43;
        const auto until = budget.stats.nodes+effort*1'000'000;
        for (auto c : choices) {
            if (budget.stats.nodes>=until) break;
            Board q = pos;
            q.play(Defend,c.move);
            auto v = trial(q,int(until-budget.stats.nodes),stock>=2 ? 512 : 8,false);
            if (v.nomate()) return c.move;
            if (v.mate()) continue;
            if (split && refuted(q,horizon)) return c.move;
            break;
        }
        return {};
    };
    return choose(choose,b,0,pieces>=5 && count(b.occupied)<=6 ? 1 : 0);
}

Value Solver::Impl::search_root(Board& b, Side turn) {
    auto v = probe(position_key(b.key,turn),b.hand[Attack],0);
    if (v.solved()) return v;
    return root_passes(b,turn,Inf);
}

Value Solver::Impl::root_passes(Board& b, Side turn, PN threshold) {
    // Decide once whether this entire tree has the ordinary move set,
    // unrestricted history and the standard proof-number estimates.
    if (strategy==Strategy::Solve && reply_width==1 && !frame_offset &&
        !history.restricted() && !history.watch) {
        return turn==Attack ? dfpn<Attack,Pass::Direct>(b,0,threshold,threshold)
                            : dfpn<Defend,Pass::Direct>(b,0,threshold,threshold);
    }
    return turn==Attack ? dfpn<Attack>(b,0,threshold,threshold)
                        : dfpn<Defend>(b,0,threshold,threshold);
}

// A major piece in hand is sometimes more useful for a short exchange
// than for starting a long chase. Look for a small number of checking
// drops relative to checks by pieces already on the board. Require
// more reserves for the attacker, since interpositions can dominate.
bool Solver::Impl::few_slider_drops(const Board& b) {
    Hand h = b.hand[Attack], g = b.hand[Defend];
    if (!number(h,Rook) && !number(h,Bishop)) return false;
    if (nonpawn_count(h)+number(h,Pawn)<=nonpawn_count(g)+number(g,Pawn)) return false;
    MoveList checks;
    b.generate(Attack,checks);
    int board = 0, rooks = 0, bishops = 0;
    for (Move m : checks) {
        if (!m.is_drop()) ++board;
        else if (m.before==Rook) ++rooks;
        else if (m.before==Bishop) ++bishops;
    }
    return (rooks && rooks<board) || (bishops && bishops<board);
}

// Repeated checks on a crowded board can keep predicting the same
// pattern even when a different line is needed. Try one pass without
// that prediction, taking the king's mobility and sibling costs into
// account. Keep all proven entries and consume the original limits.
// A length query can then fall back to its exact search window.
Value Solver::Impl::initial_proof(Board& b, Side turn, bool limited) {
    weigh_flights = false;
    if (!limited && turn==Defend && history.end>=16 &&
        (count(b.occupied)>=32 || knight_checks(b))) {
        // A long supplied prefix can turn an otherwise winning check
        // into a short refutation. Look for it before predicting checks.
        auto v = scout(b,turn,0,Strategy::Escape,LongEscape,Inf);
        if (v.nomate()) {
            set_strategy(Strategy::Escape,LongEscape);
            reply_width = 3;
        }
        if (v.solved()) return v;
    }
    if (count(b.occupied)>=24) {
        auto v = raw_value(b,turn);
        if (!v.solved() && !limited && !history.restricted() && turn==Defend &&
            count(b.occupied)>=32) {
            // A long chase usually reaches a deep checking line very
            // quickly. If prediction stalls near the root, try finding
            // one escape, accounting for more than the most expensive
            // check. Keep the entries and the original resource limits.
            v = scout(b,turn,0,Strategy::Solve,200'000,Inf);
            if (!v.solved() && budget.stats.depth<112) {
                v = scout(b,turn,0,Strategy::Escape,LongEscape,Inf,0,3);
                if (v.nomate()) {
                    set_strategy(Strategy::Escape,LongEscape);
                    reply_width = 3;
                }
            }
        }
        bool retry = true;
        if (!v.solved()) {
            if (!limited && turn==Attack && !history.restricted())
                v = cycle_scout(b,retry);
            else v = scout(b,turn,0,Strategy::Solve,4'000'000,Inf);
        }
        if (retry && !v.solved()) {
            // With an empty attacking hand and almost all pieces still
            // on the board, difficult checks can be concentrated in
            // just one interposition. If the first pass stayed shallow,
            // compare more replies before expanding that subtree.
            const bool wide = turn==Attack && !limited && !history.restricted() &&
                              !b.hand[Attack] && count(b.occupied)>=36 && budget.stats.depth<160;
            v = scout(b,turn,0,Strategy::Retry,4'600'000,Inf,0,wide ? 3 : 1);
            if (wide && v.nomate()) {
                set_strategy(Strategy::Retry);
                reply_width = 3;
            }
        }
        if (limited || v.solved()) return v;
    } else {
        auto v = raw_value(b,turn);
        if (!v.solved() && !limited && turn==Attack &&
            !history.restricted() && !history.watch && !frame_offset) {
            // Compare king flights and the cost of sibling checks from
            // the first visit. A previous checking sequence is a poor
            // predictor when both hands and the king's exits keep changing.
            // When several drops compete with board checks, prefer
            // moves which also cover existing escapes. Retain this
            // setting for any later reconstruction of a disproof.
            weigh_flights = b.side[Attack] && nonpawn_count(b.hand[Attack])>=2;
            v = dfpn<Attack,Pass::Tactical>(b,0,Inf,Inf);
            if (v.nomate()) set_strategy(Strategy::Tactical);
            return v;
        }
        // On open boards, a repeated check can lead the king back and
        // forth instead of advancing the mate. First compare replies
        // without pattern prediction. With many drops in hand give
        // costly sibling checks more weight.
        const int pieces = nonpawn_count(b.hand[Attack]);
        const auto mode = pieces>=4 ? Strategy::Escape : Strategy::Open;
        const bool wide = !limited && turn==Defend && pieces>=5;
        int effort = wide ? WideEscape : 8'000'000;
        if (!v.solved()) v = scout(b,turn,0,mode,effort,Inf);
        // Rebuilding a disproof may require finding the same escapes
        // again. Keep the ordering that found them for restore_reply().
        if (!limited && v.nomate()) set_strategy(mode,effort);
        if (limited || v.solved()) return v;
        if (turn==Defend && !archive.enabled && history.end>=0) {
            if (Move m = tactical_escape(b)) {
                auto loss = Value::lose(b.hand[Attack]);
                loss.best = m.code;
                return loss;
            }
        }
    }
    return search_root(b,turn);
}

// A conditional refutation without a recorded move or a displaced entry
// may still be needed by the proof checker. Keep the exact ancestor path
// in place while looking for a reply.
std::uint16_t Solver::Impl::restore_reply(Board& b, int ply) {
    auto v = probe(position_key(b.key,Defend),b.hand[Attack],ply);
    if (!v.nomate() || !v.best) {
        // Restore a displaced reply in the order that found the disproof.
        // Switching to pattern prediction here can start a much longer
        // chase, even with the ancestors of the original refutation.
        if (strategy==Strategy::Tactical || strategy==Strategy::Rivals) {
            assert(!frame_offset && !history.restricted() &&
                   !history.watch);
            v = strategy==Strategy::Rivals ? dfpn<Defend,Pass::Rivals>(b,ply,Inf,Inf)
                                          : dfpn<Defend,Pass::Tactical>(b,ply,Inf,Inf);
        } else {
            v = dfpn<Defend>(b,ply,Inf,Inf);
        }
    }
    if (!v.nomate() || !v.best) throw Stop{"inconsistent proof"};
    return v.best;
}

// A proof without a length constraint can refute every window at once.
// Only spend a small part of the search on it. Keep the outer stack and
// the caller's limits intact even if a speculative line is interrupted.
Value Solver::Impl::scout(Board b, Side turn, int ply, Strategy mode, int nodes, PN threshold,
                          int horizon, int width, PN sibling_cap) {
    assert(strategy == Strategy::Solve);
    const auto outer = budget.limits.nodes;
    const int previous_depth = budget.stats.depth;
    // An unrestricted proof can follow a long cycle far outside the
    // requested length. Give the bounded search a chance in that case.
    if (horizon && nodes>=LongEscape) {
        budget.progress.max_depth = std::max(budget.progress.max_depth,previous_depth);
        budget.stats.depth = 0;
        budget.scout_depth = ply + std::max(96,3*horizon);
        budget.depth_after = budget.stats.nodes + 8'000'000;
    }
    const auto cutoff = budget.stats.nodes+nodes;
    const bool local = !outer || cutoff < outer;
    if (local) budget.limits.nodes = cutoff;
    frame_offset = ply;
    set_strategy(mode,nodes);
    if (sibling_cap) escape_cap = sibling_cap;
    // On a crowded board with few pieces in hand it can be very costly
    // to stick to the first type of interposition. With an open board
    // the extra children would instead multiply at each sliding check.
    if (width) {
        reply_width = width;
    } else if (history.prefix_probe()) {
        // A member of an escape set or a test for late rejoins gets
        // only part of the budget, but has the same unbounded horizon.
        escape_cap = 512;
        reply_width = turn==Attack || count(b.occupied)>=32 || knight_checks(b) ? 3 : 1;
    } else if (mode==Strategy::Escape && nodes>=LongEscape && turn==Defend) {
        bool branch = !ply && history.end>=0;
        if ((count(b.occupied)>=32 && (branch || (joint && ply==1))) ||
            ((branch || horizon) && knight_checks(b))) reply_width = 3;
    }
    auto restore = [&] {
        budget.limits.nodes = outer;
        budget.stats.depth = std::max(budget.stats.depth,previous_depth);
        budget.scout_depth = MaxPly;
        frame_offset = 0;
        set_strategy(Strategy::Solve);
    };
    Value v;
    try {
        if (mode==Strategy::Tactical || mode==Strategy::Rivals) {
            assert(turn==Attack && !ply && !history.restricted() &&
                   !history.watch);
            v = mode==Strategy::Rivals ? dfpn<Attack,Pass::Rivals>(b,0,threshold,threshold)
                                       : dfpn<Attack,Pass::Tactical>(b,0,threshold,threshold);
        } else if (history.avoiding()) {
            assert(turn==Defend && mode==Strategy::Escape);
            v = dfpn<Defend,Pass::Virtual>(b,0,threshold,threshold);
        } else {
            v = root_passes(b,turn,threshold);
        }
    } catch (Stop stop) {
        restore();
        path.clear();
        if (std::string_view(stop.reason)!="depth" &&
            (!local || std::string_view(stop.reason)!="nodes")) throw;
        return Value::estimate(1,1,0);
    } catch (...) {
        restore();
        path.clear();
        throw;
    }
    restore();
    return v;
}

Solver::Solver(int hash_mib) : impl_(std::make_unique<Impl>(hash_mib)) {}
Solver::~Solver() = default;
}  // namespace tsume
