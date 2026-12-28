#include "engine.hpp"
#include "proof_numbers.hpp"
#include <cmath>

namespace tsume {
using namespace search;
namespace {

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
        if (restricted && history.prefix_probe()) search_path[ply-1] = candidate;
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
            auto v = joint->rejoin(history,original,h,{search_path,std::size_t(ply)});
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
    unsigned worst = ~0u, previous = 0;
    for (int i=0; i<4; ++i) {
        Slot e = bucket.read(i);
        if (e.empty()) { target=i; ++table.used; break; }
        // Keep a proof covering more hands when it also has an
        // equal or tighter bound. Never generalise an ancestor condition.
        if (e.matches(key) && v.solved() && !v.conditional() &&
            !history.restricted() && !history.watch && e.type()!=Slot::Conditional) {
            if (e.type()==Slot::Win && v.mate()) {
                if (covers(v.hand,e.hand()) && e.length()<=v.len) return;
                if (covers(e.hand(),v.hand) && v.len<=e.length()) { target=i; break; }
            } else if (e.type()==Slot::Loss && v.nomate()) {
                if (covers(e.hand(),v.hand)) return;
                if (covers(v.hand,e.hand())) { target=i; break; }
            } else if (e.type()==Slot::Open &&
                       (v.mate() ? covers(e.hand(),v.hand) : covers(v.hand,e.hand()))) {
                target = i;
                break;
            }
        }
        if (e.matches(key) && v.hand == e.hand()) {
            if (e.type()==Slot::Open) previous = e.priority();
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
    // Repeated visits can each be cheap even for the most expensive
    // move in the tree. Accumulate their work for replacement only.
    if (!v.conditional()) weight += previous;
    bucket.put(target,Slot::make(key,v,weight));
}

#include "dfpn_search.hpp"

Value Solver::Impl::raw_value(const Board& b, Side turn) {
    return probe(position_key(b.key,turn),b.hand[Attack],0);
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
        auto v = engine->scout(b,Defend,0,WideEscape,Inf);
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
        if (!pilot || cap==8)
            return e.scout(q,Attack,0,allowance,pilot ? 512 : Inf);
        // A single interrupted search can leave the root at (1,1).
        // Keep the last measured ratio as the thresholds grow.
        auto last = Value::estimate(1,1,0);
        for (PN th=32; ; th*=2) {
            int left = allowance-int(e.budget.stats.nodes-budget.stats.nodes);
            if (left<100) break;
            auto v = e.scout(q,Attack,0,left,th>=65536 ? Inf : th);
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
    auto v = raw_value(b,turn);
    if (v.solved()) return v;
    return root_passes(b,turn,Inf);
}

Value Solver::Impl::main_passes(Board& b, Side turn, std::shared_ptr<CheckHints>& hints,
                                std::uint64_t interval) {
    if (!hints) {
        hints = std::make_shared<CheckHints>();
        hints->start_local();
    }
    hints->phase = CheckHints::Smooth;
    auto search = [&] {
        return turn==Attack
            ? dfpn<Attack,Pass::Main>(b,0,Inf,Inf,false,hints.get())
            : dfpn<Defend,Pass::Main>(b,0,Inf,Inf,false,hints.get());
    };
    // A large lead for a single branch can persist through many
    // expansions. Back up open estimates all the way to the root
    // before trying a different aggregation. Count every visit.
    hints->checkpoint = budget.stats.nodes+interval;
    auto v = search();
    if (v.solved()) return v;
    hints->phase = CheckHints::Linear;
    hints->checkpoint = budget.stats.nodes+interval;
    v = search();
    if (v.solved()) return v;
    // Refresh the model of move success and allow competing
    // interpositions. The caller's limits and history still apply.
    hints = std::make_shared<CheckHints>();
    hints->phase = CheckHints::Wide;
    hints->start_local();
    return search();
}

Value Solver::Impl::root_passes(Board& b, Side turn, PN threshold) {
    // A side variation can demand a full proof. Share move-ordering
    // observations between these searches, but give each one its own
    // checkpoints and skip the initial pilot on each sibling.
    if (bounds.data && threshold==Inf && !history.avoiding())
        return main_passes(b,turn,budget.scout_hints,1u<<26);
    // Decide once whether this entire tree has the ordinary move set,
    // unrestricted history and the standard proof-number estimates.
    if (!frame_offset &&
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

// The raw proof has no length limit. Only a caller already solving a
// bounded query may abandon this preliminary pass and use its own search.
Value Solver::Impl::initial_proof(Board& b, Side turn, bool limited) {
    // Use the same initial search for a window. A failed attempt
    // conveys no bound and must leave the original board intact.
    if (limited) {
        Board copy = b;
        Value result;
        try {
            if (try_nodes(8'600'000,[&] { result = initial_proof(copy,turn,false); }))
                return result;
        } catch (Stop stopped) {
            if (std::string_view(stopped.reason)!="depth") throw;
            path.clear();
        }
        return Value::estimate(1,1,b.hand[Attack]);
    }
    // First try a narrow DF-WPN search. It sees exactly the same legal
    // moves, ancestors and hash table as the main pass. Its work counts
    // against both the caller's limits and progress reports.
    if (!history.avoiding()) {
        auto hints = std::make_shared<CheckHints>();
        hints->assess = budget.stats.nodes+(1u<<15);
        Board probe = b;
        Value result;
        try {
            if (try_nodes(1u<<20,[&] {
                result = turn==Attack
                    ? dfpn<Attack,Pass::Tactical>(probe,0,Inf,Inf,false,hints.get())
                    : dfpn<Defend,Pass::Tactical>(probe,0,Inf,Inf,false,hints.get());
            }) && result.solved()) return result;
        } catch (Stop stop) {
            const std::string_view reason = stop.reason;
            if (reason!="depth" && reason!="wide tree") throw;
            path.clear();
        }
        auto known = raw_value(b,turn);
        if (known.solved()) return known;
        hints->start_local();
        return main_passes(b,turn,hints,1u<<28);
    }
    return search_root(b,turn);
}

// A conditional refutation without a recorded move or a displaced entry
// may still be needed by the proof checker. Keep the exact ancestor path
// in place while looking for a reply.
std::uint16_t Solver::Impl::restore_reply(Board& b, int ply) {
    auto v = probe(position_key(b.key,Defend),b.hand[Attack],ply);
    if (!v.nomate() || !v.best) {
        v = dfpn<Defend>(b,ply,Inf,Inf);
    }
    if (!v.nomate() || !v.best) throw Stop{"inconsistent proof"};
    return v.best;
}

// A proof without a length constraint can refute every window at once.
// Only spend a small part of the search on it. Keep the outer stack and
// the caller's limits intact even if a speculative line is interrupted.
Value Solver::Impl::scout(Board b, Side turn, int ply, int nodes, PN threshold,
                          int horizon) {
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
    auto restore = [&] {
        budget.limits.nodes = outer;
        budget.stats.depth = std::max(budget.stats.depth,previous_depth);
        budget.scout_depth = MaxPly;
        frame_offset = 0;
    };
    Value v;
    try {
        if (history.avoiding()) {
            assert(turn==Defend);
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
