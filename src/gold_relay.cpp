#include "engine.hpp"
#include <cstring>
#include <unordered_map>

namespace tsume::search {
namespace {

// When a row of golds takes the king between two exchange points, each
// trip can change the next guard or the piece available for the next trip.
// Explore just the *observed* routes through a graph of real positions. One extra
// check and moving block can shift a distant guard between trips.
using Line = std::vector<Move>;
using Span = std::span<const Move>;
bool same(const Board& a, const Board& b) {
    return a.hand[Attack]==b.hand[Attack] && a.hand[Defend]==b.hand[Defend] &&
           !std::memcmp(a.cell,b.cell,sizeof(a.cell));
}

struct Leg {
    Line moves;
    int to;
    Move block;
};
struct StopRelay {};

struct Relay {
    Budget& budget;
    std::uint64_t end;
    explicit Relay(Budget& b) : budget(b), end(b.stats.nodes+250'000) {}
    void visit() {
        if (budget.stats.nodes>=end) throw StopRelay{};
        budget.visit(0);
    }

    std::vector<Span> laps;
    int start = -1;
    // Use a repeated contact check as a boundary. Between two such
    // checks, look for a knight interposition, a checking knight drop
    // and the return of a pawn or lance to its original owner.
    bool detect(Span seen) {
        auto anchor = [seen](int i) {
            Move a = seen[i], d = seen[i+1];
            return a.is_drop() && (a.before==Lance || a.before==Pawn) &&
                   d.before==King && file(a.to())==file(d.from()) &&
                   distance(a.to(),d.from())==1;
        };
        int visits[81]{}, top = 0, square = 0;
        for (int i=0; i+1<int(seen.size()); i+=2) {
            if (!anchor(i)) continue;
            int sq = seen[i].to();
            if (++visits[sq]>top) {
                top = visits[sq];
                square = sq;
            }
        }
        if (top<5) return false;
        int last = -1;
        for (int i=0; i+1<int(seen.size()); i+=2) {
            if (!anchor(i) || seen[i].to()!=square) continue;
            int base = std::exchange(last,i);
            if (base<0 || i-base<16 || i-base>96) continue;
            auto span = seen.subspan(base,i-base);
            int drops[4]{}, n = 0;
            for (int j=0; j<i-base; ++j) {
                if (!span[j].is_drop()) continue;
                if (n<4) drops[n] = j;
                ++n;
            }
            if (n!=4 || drops[1]%2!=1 || drops[2]%2!=0 || drops[3]%2!=1 ||
                span[drops[1]].before!=Knight || span[drops[2]].before!=Knight ||
                span.front().before!=span[drops[3]].before) continue;
            if (start<0) start = base;
            laps.push_back(span);
        }
        return laps.size()>=4;
    }

    struct State { Board pos; std::vector<int> moves; bool stack = false; };
    std::vector<State> states;
    std::vector<Leg> legs;
    std::unordered_map<Key,int> heads;
    int add(const Board& b) {
        Key key = b.key ^ Key(b.hand[Attack])*0x5dde51203858256bULL;
        auto [it,fresh] = heads.try_emplace(key,int(states.size()));
        if (fresh) {
            if (states.size()>=512) throw StopRelay{};
            states.push_back({b,{}});
        } else if (!same(b,states[it->second].pos)) throw StopRelay{};
        return it->second;
    }

    Line trail;
    // After the knight has been taken, allow a closer sliding check
    // and a moving block. Either can change the next trip's options.
    void step(int parent, const Board& b, Span remaining) {
        int king = b.king[Defend];
        auto steps = [king](int sq) {
            return std::abs(file(sq)-file(king))+std::abs(rank(sq)-rank(king));
        };
        MoveList checks;
        visit();
        b.generate(Attack,checks);
        for (Move a : checks) {
            if (a.is_drop() || a.capture || steps(a.to())>=steps(a.from()) ||
                (file(a.from())!=file(a.to()) && rank(a.from())!=rank(a.to()))) continue;
            Board next = b;
            next.play(Attack,a);
            MoveList replies;
            visit();
            next.generate(Defend,replies);
            for (Move d : replies) {
                if (!d.interposes() || d.before<=Knight || file(d.from())!=file(d.to())) continue;
                Board after = next;
                after.play(Defend,d);
                trail.push_back(a);
                trail.push_back(d);
                follow(parent,after,remaining,d);
                trail.resize(trail.size()-2);
            }
        }
    }

    // Replay the itinerary, varying the small drops and the piece
    // that takes the checking knight. Even substituted moves come
    // from the legal move generator in the new position.
    void follow(int parent, const Board& b, Span future, Move block = {}) {
        visit();
        if (future.empty()) {
            int id = add(b);
            auto& list = states[parent].moves;
            for (int i : list) if (legs[i].to==id) return;
            if (legs.size()>=4096) throw StopRelay{};
            list.push_back(int(legs.size()));
            legs.push_back({trail,id,block});
            return;
        }
        Side side = trail.size()%2 ? Defend : Attack;
        auto expected = future.front();
        bool capture = side==Defend && trail.back().is_drop() &&
                       expected.to()==trail.back().to();
        MoveList legal;
        b.generate(side,legal);
        for (Move m : legal) {
            if (m.to()!=expected.to()) continue;
            if (capture) {
                if (!m.capture || m.before==King) continue;
            } else if (expected.is_drop()) {
                if (!m.is_drop()) continue;
                if (expected.before==Knight ? m.before!=Knight :
                    m.before!=Pawn && m.before!=Lance) continue;
            } else if (m!=expected) continue;
            Board next = b;
            next.play(side,m);
            trail.push_back(m);
            follow(parent,next,future.subspan(1),block);
            if (capture && !block && m.capture==Knight) step(parent,next,future.subspan(1));
            trail.pop_back();
        }
    }

    // Prefer sustained exchanges and a guard shuttling back and forth.
    // Bias a change of guard toward the trip that gains a non-pawn.
    // This ranks proposed lines only. Every check and every reply still
    // has to be solved in the ordinary search.
    struct Best {
        int changes = 0, value = 0;
        std::vector<int> route;
    };
    std::unordered_map<int,Best> saved;
    Best plan(int id, Move previous, int depth, bool fresh) {
        visit();
        if (depth>160) throw StopRelay{};
        const int key = id*32768+previous.code;
        if (fresh) {
            auto it = saved.find(key);
            if (it!=saved.end()) return it->second;
        }
        auto& here = states[id];
        here.stack = true;
        Best best;
        for (int index : here.moves) {
            auto& leg = legs[index];
            auto& there = states[leg.to];
            Move d = leg.block;
            if (there.stack || (d && previous &&
                (d.from()!=previous.to() || d.to()!=previous.from()))) continue;
            auto option = plan(leg.to,d ? d : previous,depth+1,bool(d));
            ++option.value;
            if (d) {
                ++option.changes;
                option.value += 6*(nonpawn_count(there.pos.hand[Attack])-
                                   nonpawn_count(here.pos.hand[Attack]));
            }
            if (option.changes<best.changes ||
                (option.changes==best.changes && option.value<=best.value)) continue;
            option.route.push_back(index);
            best = std::move(option);
        }
        here.stack = false;
        if (fresh) saved.emplace(key,best);
        return best;
    }

    // A knight can check on either side of a file. When a gold
    // immediately returns after the drop, try dropping two pairs
    // earlier. Only take the shortcut if board and hands agree.
    void append(Board b, Span moves, Line& line, bool shorten) {
        for (int j=0; j<int(moves.size()); j+=2) {
            if (shorten && j+8<=int(moves.size()) && moves[j+4].is_drop() &&
                moves[j+4].before==Knight &&
                moves[j+2].from()==moves[j+6].to() && moves[j+2].to()==moves[j+6].from()) {
                Board end = b, quick = b;
                for (int i=0; i<8; ++i) end.play(i%2?Defend:Attack,moves[j+i]);
                auto size = line.size();
                for (int i : {4,5,0,1}) {
                    visit();
                    MoveList choices;
                    Side turn = i%2 ? Defend : Attack;
                    quick.generate(turn,choices);
                    Move m = choices.find(moves[j+i].code);
                    if (!m) break;
                    quick.play(turn,m);
                    line.push_back(m);
                }
                if (line.size()==size+4 && same(end,quick)) {
                    j += 6;
                    b = quick;
                    continue;
                }
                line.resize(size);
            }
            b.play(Attack,moves[j]);
            b.play(Defend,moves[j+1]);
            line.push_back(moves[j]);
            line.push_back(moves[j+1]);
        }
    }
};
} // namespace

std::vector<Move> GoldRelay::extend(const Board& root, int& period, Budget& budget) {
    Relay r(budget);
    if (tried || !r.detect(observed)) return {};
    tried = true;
    Board b = root;
    Line line;
    try {
        for (int i=0; i<r.start; ++i) {
            r.visit();
            MoveList legal;
            Side side = i%2 ? Defend : Attack;
            b.generate(side,legal);
            auto m = legal.find(observed[i].code);
            if (!m) return {};
            b.play(side,m);
            line.push_back(m);
        }
        r.add(b);
        for (int i=0; i<int(r.states.size()); ++i) {
            // Following a leg can reallocate states.
            Board from = r.states[i].pos;
            for (auto lap : r.laps) r.follow(i,from,lap);
        }
        auto best = r.plan(0,{},0,true);
        auto& path = best.route;
        int id = 0;
        std::vector<Lap> points;
        for (auto it=path.rbegin(); it!=path.rend(); ++it) {
            auto& leg = r.legs[*it];
            // A cached tail may have been ranked under different
            // ancestors. Never project a repeated anchor position.
            r.states[id].stack = true;
            if (r.states[leg.to].stack) break;
            int from = int(line.size());
            if (line.size()+leg.moves.size()>=MaxPly) break;
            r.append(r.states[id].pos,leg.moves,line,it!=path.rbegin());
            if (leg.block) points.push_back({from,int(line.size())});
            id = leg.to;
        }
        if (points.size()<2 || line.size()<=observed.size()) return {};
        period = int(r.laps.front().size())/2;
        changes = std::move(points);
        return line;
    } catch (StopRelay&) { return {}; }
}
} // namespace tsume::search
