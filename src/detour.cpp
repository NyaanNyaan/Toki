#include "engine.hpp"

namespace tsume {
using namespace search;

// Read a possible detour from a physical proof. A checking slider
// sometimes has to capture a remote block before the actual resistance.
// Try omitting that pair and moving the slider from its old square.
// This is just a suggestion: the full minimax check below must still
// establish both inequalities and test every omitted defence.
static std::vector<Move> propose(const Board& start, std::span<const Move> raw,
                                 std::span<const Move> line, int at, const History& history,
                                 bool shorten) {
    Board b = start;
    std::vector<Move> result;
    MoveList legal;
    for (int i=0; i<int(raw.size()); ++i) {
        Side turn = Side(i&1);
        Move next = raw[i];
        if (shorten && turn==Defend && next.is_drop() && i+1<int(raw.size())) {
            Move take = raw[i+1];
            if (!take.is_drop() && !take.promotes() && take.to()==next.to() &&
                (table::between[b.king[Defend]][take.from()] & bit(next.to()))) {
                ++i;
                continue;
            }
        }
        b.generate(turn,legal);
        Move m = legal.find(next.code);
        if (!m && shorten && turn==Attack && !next.is_drop()) {
            for (Move x : legal)
                if (!x.is_drop() && x.to()==next.to() && x.before==next.before &&
                    x.promotes()==next.promotes()) { m = x; break; }
        }
        if (!m) break;
        b.play(turn,m);
        result.push_back(m);
        Key key = position_key(b.key,other(turn));
        if (history.banned(key^history.salt,b.hand[Attack])) break;
        int j = history.find(key,b.hand[Attack],int(line.size()));
        if (j<=at || int(result.size())<=j-at) continue;
        if (result.size()+line.size()-j>=MaxPly) break;
        Board reference = start;
        for (int k=at; k<j; ++k) reference.play(Side((k-at)&1),line[k]);
        if (!same_position(b,reference)) continue;
        result.insert(result.end(),line.begin()+j,line.end());
        return result;
    }
    return {};
}

// A restoration proved for the original line may pass through a
// position which is forbidden after the alternative check. Give the
// variation its own fixed history and its own set of exemptions. Even
// the suffix after the tentative join must be proved from scratch.
bool Solver::Impl::check_detour(const Board& start, std::span<const Move> line, int at,
                                 Notice& event) {
    assert(history.end==at && !retraced.empty());
    if (history.prior && history.prior->end+1+at>=MaxPly) return false;
    bool later = std::any_of(retraced.begin(),retraced.end(),[&](const Retraced& r) {
        return r.squares && history.find(position_key(r.pos.key,Defend),r.pos.hand[Attack],
                                        int(line.size()))>at;
    });
    if (!later) return false;
    Board after = start;
    after.play(Attack,event.move);
    Board b = after;
    b.key ^= history.salt;
    std::vector<Move> raw{event.move};
    for (int i=1; i<MaxPly-1; ++i) {
        Side turn = Side(i&1);
        Value v = raw_value(b,turn);
        if (!v.mate() || !v.best) break;
        budget.visit(i,&b);
        auto& moves = frame(0).moves();
        b.generate(turn,moves);
        Move m = moves.find(v.best);
        if (!m) break;
        raw.push_back(m);
        b.play(turn,m);
    }
    auto route = propose(start,raw,line,at,history,true);
    if (route.empty()) route = propose(start,raw,line,at,history,false);
    if (route.empty()) return false;

    auto prefix = std::make_shared<History>();
    int count = 0;
    auto append = [&](const History& h) {
        for (int i=0; i<=h.end; ++i) prefix->add(count++,h.nodes[i].key,h.nodes[i].hand);
    };
    if (history.prior) append(*history.prior);
    append(history);
    prefix->set(count-1);
    budget.mark("detour",at+1,line[at],event.move);
    auto previous = std::make_unique<History>(history);
    auto frozen = std::move(retraced);
    auto progress = budget.progress;
    // Inner loop numbers are relative to the proposed continuation.
    // Keep the user's progress stream anchored to the original check.
    auto observer = budget.observer;
    Budget::Observer forward = [&](const Stats& stats, const Progress&) {
        (*observer)(stats,progress);
    };
    // Use the same hash allocation. Do not import scores in either
    // direction across the change of prefix and scoring rules.
    auto restore = [&] {
        budget.observer = observer;
        fresh_scores(start);
        history = *previous;
        retraced = std::move(frozen);
        budget.progress = progress;
    };
    bool confirmed = false;
    try {
        if (observer) budget.observer = &forward;
        fresh_scores(start);
        history.prior = prefix;
        VerifyOptions opt;
        opt.optimal_only = true;
        opt.ignore_retraces = true;
        opt.explain = false;
        Verification trial;
        if (verify_recorded(start,route,opt,trial,nullptr,true) && !trial.surplus) {
            // Keep the variation's bounds and prefix while switching
            // the *targets* of the join back to the original line.
            history = *previous;
            history.prior = prefix;
            history.set(-1);
            history.verified = 0;
            budget.observer = observer;
            budget.progress = progress;
            budget.mark("rejoin",at+1,line[at],event.move);
            event.length = int(route.size());
            event.surplus = false;
            event.branch_retrace_groups = discounted_groups();
            event.branch_retrace_loops = int(trial.retrace_loops.size());
            rejoins(after,line,at,score(event.length-1),event,true);
            confirmed = true;
        }
    } catch (...) {
        restore();
        throw;
    }
    restore();
    return confirmed;
}

}  // namespace tsume
