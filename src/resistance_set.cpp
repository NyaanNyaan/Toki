#include "engine.hpp"
#include "ray.hpp"
#include <array>
#include <cmath>

namespace tsume {
using namespace search;

// Before a rook sacrifice the same lance checks can recur for a long
// time without giving up the rook. Prove a score bound for the detours.
// Every attack in the set needs an answer for EACH check. A reply can
// lead to an older obligation, to a short independent score proof, or
// to a physical escape (possibly via the two certified sets below).
//
// The policy is deliberately separate from EscapeSet. A check refuted
// at a particular depth may still be a longer dual.
struct Solver::Impl::ResistanceSet {
    Impl& e;
    const int column;
    const int minimum; // plies, no surplus on a tie
    std::unique_ptr<Impl> short_game, independent;
    int common = 0;

    ResistanceSet(Impl& engine, int file, int plies)
        : e(engine), column(file), minimum(plies) {}

    // A pair with a futile block need not spend any plies. When in
    // doubt allow the capture for free AND let the attacker keep it.
    // Moving a piece to block and dropping a piece are different here.
    struct Block {
        int square = None;
        bool drop = false;
        bool operator==(const Block&) const = default;
        int credit() const { return square==None ? 0 : 2; }
    };
    Block block(const Board& pos, Move d) const {
        if (independent && first_block_only(pos,d)) {
            // Even a king recapture accompanied by another flight
            // cannot be a short variation here. Require a regular
            // evasion after every take, so none can mate at zero cost.
            Board b = pos;
            b.play(Defend,d);
            MoveList takes;
            b.generate(Attack,takes);
            for (Move x : takes) {
                if (x.to()!=d.to()) continue;
                Board q = b;
                q.play(Attack,x);
                if (!q.has_evasion(false,false)) return {d.to(),true};
            }
            return {};
        }
        if (d.is_drop()) return {d.to(),true};
        if (pos.lone_interposition(d)) return {d.to(),false};
        return {};
    }

    // At the rook sacrifice any physical path to a member of the
    // lance set has paid at least two plies. Earlier in the line that
    // need not suffice. Keep two tables so a hard check cannot use a
    // conditional disproof obtained with a smaller horizon.
    Value probe(const Board& b, Side turn, int nodes, int need) {
        if (!independent || need<=common) return e.escape_probe(b,turn,nodes);
        TrialBudget charge(e.budget,independent->budget);
        return independent->escape_probe(b,turn,nodes);
    }

    Value after(const Board& q, Move d, const Board& r, int nodes, int left) {
        return probe(r,Attack,nodes,left-2+block(q,d).credit());
    }

    struct Claim {
        StateKey pos;
        int previous, plies;
        Block pending;
    };
    std::vector<Claim> active;
    std::array<int,8192> heads{};

    void append(StateKey pos, int plies, Block pending) {
        auto& head = heads[pos.key&8191];
        active.push_back({pos,head,plies,pending});
        head = int(active.size());
    }

    // Only export after closing every dependency. These ordinary
    // score bounds remain local to the present line verification.
    void publish(LanceBound& bound, std::size_t start) const {
        for (auto i=start; i<active.size(); ++i) {
            const auto& claim = active[i];
            // A pending block grants an extra attacking option. Its
            // proof also holds without that option at the same cost.
            // Do not carry the credit into a different incoming edge.
            if (claim.plies>=bound.score/2)
                bound.preceding.push_back({claim.pos,claim.plies});
        }
    }

    bool covers_claim(const Board& b, int plies, Block pending) const {
        for (int i=heads[b.key&8191]; i; ) {
            const auto& c = active[i-1];
            if (c.pos.key==b.key && covers(c.pos.hand,b.hand[Attack]) &&
                c.plies>=plies+(pending==c.pending ? 0 : pending.credit())) return true;
            i = c.previous;
        }
        return false;
    }

    // Only this stack uses provisional bounds. The DFPN worker never
    // sees them, so undoing a candidate leaves its proof table valid.
    void rollback(std::size_t mark) {
        while (active.size()>mark) {
            const auto& c = active.back();
            heads[c.pos.key&8191] = c.previous;
            active.pop_back();
        }
    }

    // Absolute bound in the same easier game as prove_line_bounds(),
    // without any line or set hypotheses. Keep this table private.
    bool short_bound(Board b, int plies) {
        if (plies<1) return true;
        if (plies>19) return false;
        if (!short_game) {
            short_game = std::make_unique<Impl>(8);
            short_game->start(b,e.budget.limits,true,e.rules);
        }
        auto& t = *short_game;
        TrialBudget charge(e.budget,t.budget);
        LineProof group{0,0,0,score(plies)};
        t.joint = &group;
        struct Clear { Impl& t; ~Clear() { t.joint = nullptr; } } clear{t};
        bool held = false;
        return t.try_nodes(25'000,[&] { held = !t.can(b,Attack,score(plies)-1,0); }) && held;
    }

    // If the only evasion is a king recapture, a discount requires a
    // neutral capture. With several flights a short recapture may use
    // the captured lance, but every OTHER king flight still has to
    // lose in the neutral position. Use such a flight against both
    // options. A contact check cannot have a futile interposition.
    bool neutral_held(Board b, Move x, int plies) {
        b.play(Attack,x);
        MoveList replies;
        b.generate(Defend,replies);
        if (replies.size!=1 && (!independent || distance(b.king[Defend],x.to())!=1 ||
                                b.checkers(Defend)!=bit(x.to()))) return false;
        b.give_back(Lance);
        for (Move d : replies) {
            if (d.before!=King) continue;
            if (replies.size==1 ? d.to()!=x.to() : d.to()==x.to()) continue;
            Board next = b;
            next.play(Defend,d);
            if (covers_claim(next,plies,{}) || probe(next,Attack,185'000,plies).nomate() ||
                short_bound(next,plies)) return true;
        }
        return false;
    }

    // The ordinary price has already been established at this
    // diagram. Check every possible discounted capture separately.
    bool covers_drop(const Board& b, int plies, Block pending) {
        if (!pending.drop || !covers_claim(b,plies,{})) return false;
        MoveList checks;
        b.generate(Attack,checks);
        for (Move x : checks) {
            if (x.to()!=pending.square) continue;
            if (x.before!=Lance || x.capture!=Lance || !neutral_held(b,x,plies)) return false;
        }
        return true;
    }

    struct Reply { Move d; double merit; };
    struct Task { Move x; std::vector<Reply> replies; };

    static double priority(const Board& b, Move x, Move d, Value v, const Board& child) {
        const int k = b.king[Defend];
        MoveList checks;
        child.generate(Attack,checks);
        double merit = 0.75*std::log(double(v.pn)/v.dn)-0.08*checks.size;
        if (d.capture) merit += raw(d.capture)>=Bishop ? 16 : 4;
        if (d.capture && raw(d.capture)>=Bishop) {
            // Taking the horse with a different man can keep the rook
            // screened for the rest of the chase.
            for (Bits r=b.pieces[Attack][Rook]; r;) {
                const int sq = pop(r);
                if (rank(sq)!=rank(d.from()) && file(sq)!=file(d.from())) continue;
                if (!(table::between[sq][d.from()] & b.occupied)) { merit -= 10; break; }
            }
            if (d.before==Tokin) merit += 3;
        }
        if (d.before==King) {
            merit += d.capture ? 0.30 : 0.25;
            if (d.capture && raw(d.capture)==Lance) merit -= 9;
            if (x.before==Dragon && !d.capture) merit += 2;
        }
        if (d.is_drop()) {
            if (x.before==Lance && d.before==(x.is_drop() ? Lance : Gold) &&
                distance(d.to(),k)==1) merit += 3;
            if (d.before==Pawn) merit += 0.25;
        }
        if (d.interposes()) {
            if (x.before==Horse && distance(x.to(),d.to())==1 &&
                !many(b.pieces[Attack][Bishop])) merit += 12;
            if (d.before==Tokin) merit += rank(d.from())==rank(d.to()) ? 6.5 : 0.5;
        }
        return merit;
    }

    bool prepare(Board q, Move x, int left, std::vector<Task>& todo) {
        q.play(Attack,x);
        MoveList replies;
        q.generate(Defend,replies);
        for (Move d : replies) {
            Board r = q;
            r.play(Defend,d);
            Block next = block(q,d);
            if (covers_claim(r,left-2,next) ||
                (independent && next.drop && covers_drop(r,left-2,next)) ||
                (left<=13 && short_bound(r,left-2+next.credit()))) return true;
        }
        auto t = probe(q,Defend,12'000,left);
        if (t.nomate()) return true;
        if (t.mate() && left>21) return false;
        std::vector<Reply> options;
        for (Move d : replies) {
            Board r = q;
            r.play(Defend,d);
            auto v = after(q,d,r,11'000,left);
            if (v.nomate()) return true;
            if (!v.mate() || left<=21) options.push_back({d,priority(q,x,d,v,r)});
        }
        if (options.empty()) return false;
        std::stable_sort(options.begin(),options.end(),[](Reply a, Reply b) {
            return a.merit>b.merit;
        });
        todo.push_back({x,std::move(options)});
        return true;
    }

    bool answer(Board q, const Task& t, int depth, int plies, int left) {
        Move x = t.x;
        const int k = q.king[Defend];
        bool along = file(x.to())==file(k) &&
                     (x.before==Gold || x.before==Lance || x.before==Pawn);
        bool major = x.before==Horse || x.before==Dragon;
        bool several = many(q.pieces[Defend][Gold]);
        int effort = 1'120'000;
        if (!rank(k) && (x.before!=Lance || !x.promotes())) effort = 1'300'000;
        else if (x.before==Lance && x.promotes() && rank(x.to())) effort = 970'000;
        else if (x.before==Lance && x.is_drop() && file(k)!=column) effort = 980'000;
        if (file(k)!=column) effort = std::max(effort,980'000);
        if (plies<=15) effort = std::min(effort,75'000);
        q.play(Attack,x);
        auto v = probe(q,Defend,along || major ? 15'500 : effort,left);
        if (v.nomate()) return true;
        // Before committing to a long continuation, try to refute
        // each alternative directly, starting with board moves.
        if (depth>=10 && (major || x.before==Lance) && t.replies.size()>=2) {
            auto copy = t.replies;
            std::stable_sort(copy.begin(),copy.end(),[](Reply a, Reply b) {
                return (a.d.is_drop() ? a.d.before : 0) < (b.d.is_drop() ? b.d.before : 0);
            });
            for (auto [d,merit] : copy) {
                Board r = q;
                r.play(Defend,d);
                if (after(q,d,r,copy.size()>=4 ? 372'000 : 300'000,left).nomate()) return true;
            }
        }
        if (v.mate() && left>21) return false;
        for (auto [d,merit] : t.replies) {
            Board r = q;
            r.play(Defend,d);
            auto u = after(q,d,r,49'000,left);
            int more = 0;
            if (file(r.king[Defend])!=column) more = 1'470'000;
            else if (!along && !major) more = 670'000;
            else if (major && d.capture) more = several ? 1'800'000 : 2'580'000;
            if (plies<=15) more = std::min(more,75'000);
            if (!u.solved() && more) u = after(q,d,r,more,left);
            if (u.nomate()) return true;
            Block next = block(q,d);
            if (u.mate()) {
                if (left<=21 && short_bound(r,left-2+next.credit())) return true;
            } else if (expand(r,{},depth+1,left-2,next)) return true;
        }
        return false;
    }

    bool expand(const Board& b, Move skip, int depth, int plies, Block pending) {
        if (depth && short_bound(b,plies+pending.credit())) return true;
        if (depth>64 || active.size()>=12'000) return false;
        // At full cost the attacking rook must still be on the board.
        // No sequence of free pairs can remove it.
        if (!independent && plies+pending.credit()>minimum-2 && !b.pieces[Attack][Rook])
            return false;
        if (depth) {
            auto prior = probe(b,Attack,0,plies+pending.credit());
            if (prior.solved()) return prior.nomate();
            if (covers_claim(b,plies,pending)) return true;
            if (independent && covers_drop(b,plies,pending)) return true;
        }
        const auto mark = active.size();
        append({b.key,b.hand[Attack]},plies,pending);
        std::uint16_t paid = 0;
        auto cost = [&](Move x) {
            if (x.to()!=pending.square || x.code==paid) return plies;
            if (pending.drop && x.capture==Lance && x.before==Lance && neutral_held(b,x,plies)) {
                paid = x.code;
                return plies;
            }
            return plies+2;
        };
        MoveList checks;
        b.generate(Attack,checks);
        std::vector<Task> todo;
        for (Move x : checks) {
            if (x!=skip && !prepare(b,x,cost(x),todo)) { rollback(mark); return false; }
        }
        std::stable_sort(todo.begin(),todo.end(),[](const Task& a, const Task& b) {
            return a.replies.size()<b.replies.size();
        });
        for (const auto& t : todo) {
            if (depth>=64 || !answer(b,t,depth,plies,cost(t.x))) { rollback(mark); return false; }
        }
        return true;
    }

    bool holds(const Board& b, Move main, const LanceBound& bound) {
        // A physical disproof may use the root with a weaker hand, or
        // any member of the previous proof after paying for a rook
        // capture. At a tie a return still shortens the physical proof.
        LineProof group{MaxPly-1,MaxPly-1,MaxPly-1,0};
        e.history.avoid_prefix();
        e.joint = &group;
        struct Clear {
            ResistanceSet& proof;
            ~Clear() {
                proof.e.joint = nullptr;
                if (proof.independent) proof.independent->joint = nullptr;
            }
        } clear{*this};
        int n = 0;
        for (auto pos : bound.positions) e.history.add(n++,pos.key,pos.hand);
        e.history.add(n,position_key(b.key,Attack),b.hand[Attack]);
        if (!main) {
            common = bound.score/2;
            independent = std::make_unique<Impl>(int(e.table.maximum*sizeof(Bucket)>>20));
            independent->start(b,e.budget.limits);
            independent->history.avoid_prefix();
            independent->history.add(0,position_key(b.key,Attack),b.hand[Attack]);
            independent->joint = &group;
            for (auto pos : bound.positions) append(pos,common,{});
            for (auto x : bound.preceding) append(x.pos,x.plies,{});
        }
        return expand(b,main,0,minimum,{});
    }
};

bool Solver::Impl::before_rook_loss(const Board& b, Move main, int value) {
    if (lance_bound.positions.empty() || value!=lance_bound.score+score(2) ||
        value%4!=2 || raw(main.before)!=Rook || main.is_drop() ||
        table.maximum*sizeof(Bucket)>(512u<<20)) return false;
    Board q = b;
    q.play(Attack,main);
    MoveList replies;
    q.generate(Defend,replies);
    const auto root = lance_bound.positions.front();
    for (Move d : replies) {
        if (d.to()!=main.to() || d.capture!=main.after()) continue;
        Board r = q;
        r.play(Defend,d);
        if (position_key(r.key,Attack)!=root.key || r.hand[Attack]!=root.hand) continue;
        // This reply establishes the lower bound for main. Other checks
        // must be tested individually, including after a free take.
        auto trial = std::make_unique<Impl>(int(std::min<std::size_t>(
            16,table.maximum*sizeof(Bucket)>>20)));
        trial->start(b,budget.limits);
        TrialBudget charge(budget,trial->budget);
        ResistanceSet proof{*trial,file(b.king[Defend]),value/2};
        bool valid = false;
        const int allowance = value<score(32) ? 80'000 : 2'000'000'000;
        if (!trial->try_nodes(allowance,[&] { valid = proof.holds(b,main,lance_bound); }))
            return false;
        if (valid) {
            lance_bound.preceding.clear();
            proof.publish(lance_bound,0);
        }
        return valid;
    }
    return false;
}

// A sacrifice and a pair of lance drops may occur in either order.
// A transposition only proposes the two intermediate diagrams. Each
// must resist every check, including the neutral capture of the block.
bool Solver::Impl::before_exchange(const Board& b, std::span<const Move> line, int value) {
    if (value%4!=2 || value<lance_bound.score+score(4) || line.size()<4) return false;
    Board end = b;
    end.play(Attack,line[0]);
    end.play(Defend,line[1]);
    const auto& prior = lance_bound.preceding;
    if (std::none_of(prior.begin(),prior.end(),[&](const LanceBound::Lower& x) {
            return x.pos.key==end.key && x.pos.hand==end.hand[Attack] &&
                   score(x.plies)==value-score(2);
        })) return false;
    auto trial = std::make_unique<Impl>(int(std::min<std::size_t>(
        16,table.maximum*sizeof(Bucket)>>20)));
    auto held = [&](const Board& pos, int plies, int effort) {
        trial->start(pos,budget.limits);
        TrialBudget charge(budget,trial->budget);
        ResistanceSet proof{*trial,file(pos.king[Defend]),plies};
        auto start = lance_bound.positions.size()+prior.size();
        bool valid = false;
        if (!trial->try_nodes(effort,[&] { valid = proof.holds(pos,{},lance_bound); }) ||
            !valid) return false;
        proof.publish(lance_bound,start);
        return true;
    };
    // Once the exchange has been dealt with, work backwards through
    // earlier drops, takes and flights. Always check the actual predecessor
    // from scratch. A free take can invalidate the apparent two-ply gain.
    if (value>lance_bound.score+score(4)) {
        // During the chase a lance usually has only one reply. When
        // another piece takes over, a detour can involve the entire
        // lance sequence before it rejoins a known position.
        int effort = line[0].before==Lance ? 85'000'000 : 1'200'000'000;
        return held(b,value/2,effort);
    }
    if (!line[0].is_drop() || line[0].before!=Lance ||
        !line[1].is_drop() || line[1].before!=Lance ||
        line[2].is_drop() || raw(line[2].before)!=Rook || !line[3].capture) return false;
    end.play(Attack,line[2]);
    end.play(Defend,line[3]);
    Board swapped = b;
    auto play = [&](int i) {
        MoveList legal;
        Side turn = Side(i&1);
        swapped.generate(turn,legal);
        Move m = legal.find(line[i].code);
        if (!m) return false;
        swapped.play(turn,m);
        return true;
    };
    if (!play(2) || !play(3)) return false;
    Board other = swapped;
    if (!play(0) || !play(1) || !same_position(end,swapped)) return false;

    return held(other,value/2-2,12'000'000) && held(b,value/2,12'000'000);
}

} // namespace tsume
