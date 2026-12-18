#include "engine.hpp"
#include <cmath>
#include <unordered_map>
#include <unordered_set>

namespace tsume {
using namespace search;

// A dropped knight takes one of several defenders. A neighbour
// recaptures on that square and becomes the next target. Look back
// for a circuit that replenishes the sacrificed knight by taking a
// block, then returns the king and checking slider to the same squares.
std::vector<Move> search::knight_circuit(const Board& root, std::span<const Move> path,
                                         int& period, Budget& budget) {
    for (int i=14; i+1<int(path.size()); i+=2) {
        Move take = path[i], reply = path[i+1];
        if (take.before!=Knight || take.is_drop() || !take.capture || take.promotes() ||
            reply.before!=take.capture || reply.to()!=take.to() || reply.promotes() ||
            path[i-1].before!=King || !path[i-4].is_drop() ||
            path[i-4].before!=Knight || path[i-4].to()!=take.from()) continue;
        Move slider = path[i-2];
        if (slider.after()!=Dragon && slider.after()!=Horse) continue;
        for (int j=i-12; j>=2 && i-j<=128; j-=2) {
            if (path[j-1]!=path[i-1] || path[j-2].after()!=slider.after() ||
                path[j-2].to()!=slider.to() || path[j].from()!=slider.to() ||
                !path[j+1].is_drop() || path[j+1].before!=Knight ||
                path[j+2].to()!=path[j+1].to()) continue;

            Board b = root;
            std::vector<Move> line(path.begin(),path.begin()+i+1);
            for (int k=0; k<=i; ++k) b.play(Side(k&1),path[k]);
            // Short-range promoted pieces share the gold bitboard.
            // Check the actual kind on each source square below.
            Bits left = b.attackers(take.to(),Defend);
            if (count(left)<3) return {};
            auto append = [&](Move hint) {
                if (line.size()>=1024) return false;
                Side side = Side(line.size()&1);
                MoveList legal;
                budget.visit(int(line.size()));
                b.generate(side,legal);
                Move m = legal.find(hint.code);
                if (!m) return false;
                b.play(side,m);
                line.push_back(m);
                return true;
            };
            int laps = 0;
            while (left) {
                int from = pop(left);
                if (b.cell[from]!=piece(Defend,take.capture) ||
                    !append(Move(from,take.to(),take.capture,Knight))) continue;
                for (int k=j; k<=i; ++k)
                    if (!append(path[k])) return {};
                ++laps;
            }
            if (laps<3) return {};
            period = (i-j+2)/2;
            return line;
        }
    }
    return {};
}

// Sample paths of an ordinary DFPN scout. Only a stalled search
// with a recurring sequence of replies needs a change of ordering.
struct Solver::Impl::Trace {
    static constexpr int Sample = 160*8192;
    static constexpr int Early = 65'536, Scan = 2*Early;
    static constexpr int MaxTrace = 1024;
    // One candidate per cyclic shift class of the defence sequence.
    // A hash collision here can only lose an ordering hint.
    struct Cycle {
        std::vector<Move> path;
        double merit = 0;
        int period = 0, repeats = 0, visits = 0;
    };
    std::vector<Cycle> list;
    std::unordered_map<Key,int> indices;
    std::vector<std::vector<Move>> early;
    int threshold = 24;
    std::uint64_t base = 0;
    const Cycle* selected = nullptr;
    enum class Beam { Normal, Tour, Shuttle, Twin, Trades, Row };
    Beam beam = Beam::Normal;
    int replay = 0;
    bool long_cycle = false;
    HorseShuttle shuttle;
    std::vector<Key> tried;
    PawnRun pawns;
    Circuit circuit = Circuit::Off;
    std::vector<Key> lance_approaches;
    bool lance_found = false;
    std::vector<Key> diagonal_approaches;
    std::vector<std::vector<Move>> deferred;
    bool diagonal_found = false, drop_probe = false;
    bool parallel = false;
    std::vector<Key> rook_approaches;
    bool returning = false;
    std::vector<Key> file_approaches;
    bool file_sample = false, lance_file_found = false;
    bool can_exchange() const {
        return root && many(root->pieces[Attack][Knight]) && many(root->pieces[Attack][Lance]);
    }
    int knight_period = 0;
    bool knight_blocks_found = false;
    Cycle blocked, extended, relay;
    GoldRelay gold;
    std::vector<Move> rook_trades;
    HorseRoute route;
    int first_depth = 0;

    // A board can recur while the hands change in opposite directions.
    // If each circuit consumes one kind of drop and gains another, the
    // useful endpoint may be partway through the last possible circuit.
    struct Exchange {
        Cycle cycle;
        Board tip;
        int added = 0, sample = 0;
    };
    const Board* root = nullptr;
    const Board* tip = nullptr;
    std::unordered_map<Key,Exchange> exchanges;
    int serial = 0;

    void transfers(const Path& path, const Move* moves, int size) {
        ++serial;
        if (rook_trades.empty() && size>=32)
            sample_rooks({moves,std::size_t(size)},rook_trades);
        const auto& states = path.data;
        // Only the ancestors [0,size) are live when we sample.
        for (int i=(size-1)&~1; i>=12; i-=2) {
            const auto& t = states[i];
            int link = t.prev;
            while (link && t.key!=states[link-1].key) link = states[link-1].prev;
            if (!link) continue;
            int j = link-1;
            int period = i-j;
            if ((period&1) || period<12 || period>160 || covers(t.hand,states[j].hand)) continue;
            // Test only the last pair in a run of matching positions.
            if (i+2<size && states[i+2].key==states[j+2].key) continue;
            Board b = *root;
            for (int k=0; k<j; ++k) b.play(Side(k&1),moves[k]);
            Board earlier = b;
            for (int k=j; k<i; ++k) b.play(Side(k&1),moves[k]);
            if (std::memcmp(earlier.cell,b.cell,sizeof(b.cell))) continue;

            // With the same board, legality of board moves and of pawn
            // checks is unchanged. Every drop must still be in hand.
            int end = i;
            while (end<1400) {
                Move m = moves[j+(end-i)%period];
                Side turn = Side(end&1);
                if (m.is_drop() && !(field(m.before)&b.hand[turn])) break;
                b.play(turn,m);
                ++end;
            }
            if (end-i<period || end>=1400) continue;
            Key key = position_key(b.key,Side(end&1)) ^ Key(b.hand[Attack])*0x83d071ad4e25125dULL;
            if (exchanges.size()>=128 && !exchanges.contains(key)) continue;
            auto& x = exchanges[key];
            if (x.sample!=serial) ++x.cycle.visits;
            x.sample = serial;
            if (x.added>=end-i) continue;
            x.added = end-i;
            x.tip = b;
            x.cycle.period = period/2;
            x.cycle.path.assign(moves,moves+i);
            for (int k=i; k<end; ++k) x.cycle.path.push_back(moves[j+(k-i)%period]);
        }
    }

    // Trading pawns for the defender's last non-pawn drops can give
    // the attack entirely new choices. In this case prefer the exact
    // board recurrence over a partial repetition of king moves.
    bool depleted = false;
    const Cycle* exchange(int depth, bool exhaust = false) {
        if (exhaust && (!root || !root->hand[Attack] || nonpawn_count(root->hand[Attack]) ||
                        !nonpawn_count(root->hand[Defend]))) return nullptr;
        const Cycle* choice = nullptr;
        int highest = 0;
        for (const auto& [key,x] : exchanges) {
            auto& c = x.cycle;
            if (c.visits<2 || int(c.path.size())+x.added<depth) continue;
            if (exhaust && (!(c.path.size()&1) || nonpawn_count(x.tip.hand[Defend]) ||
                            !nonpawn_count(x.tip.hand[Attack]))) continue;
            int score = c.period*x.added*c.visits;
            if (score<=highest) continue;
            highest = score;
            choice = &c;
            depleted = exhaust;
            tip = exhaust ? nullptr : &x.tip;
            replay = int(c.path.size());
        }
        return choice;
    }

    bool promising(const Cycle& c, int depth) {
        int p = c.period;
        int n = int(c.path.size());
        if (p<8 || c.visits<2 || c.repeats*2<p) return false;
        int sliders = 0, flights = 0, material = 0;
        for (int i=n-2*p; i<n; i+=2) {
            Move a = c.path[i];
            int piece = raw(a.before);
            sliders += piece==Rook || piece==Bishop;
            flights += c.path[i+1].before==King;
            if (a.is_drop() || a.capture) material = i+2;
        }
        if (sliders*2<p || flights*4<3*p) return false;
        // A stalled chase may just need more breadth. Require a whole
        // repeated circuit to justify a wide beam for a long chase.
        if (depth<=std::max(96,n+2*p) &&
            (p>=32 ? flights==p && c.repeats>=p : depth<=std::max(96,6*p))) return true;

        // Some lines have already made progress before DFPN diverged.
        // Re-solve the prefix through the last change of attacking hand.
        // The remaining flights may have taken a wrong turn. Only do
        // this for a sustained chase or a run close to the deepest leaf.
        if (material && c.repeats>=p && sliders*8>=7*p &&
            ((p<32 && flights==p && n-material<=p && depth<=2*n) ||
             (c.repeats>=2*p && depth<=n+p))) {
            replay = material;
            return true;
        }
        return false;
    }

    static Key canonical(const Move* moves, int p) {
        auto at = [=](int k) { return moves[2*(k%p)+1].code; };
        int first = 0;
        for (int i=1; i<p; ++i) {
            int n = 0;
            while (n<p && at(first+n)==at(i+n)) ++n;
            if (n<p && at(first+n)>at(i+n)) first = i;
        }
        Key key = p;
        for (int i=0; i<p; ++i) key = key*0x456f12656790703ULL+at(i+first);
        return key;
    }

    // Save just the paths on small problems. Postpone the period scan
    // until the ordinary search has needed at least 128 Ki visits.
    void sample(const Move* moves, int ply, std::uint64_t nodes) {
        if (ply>=threshold) threshold = ply+12;
        int size = std::min(ply,MaxTrace);
        if (nodes<Scan) {
            if (size>=24) early.emplace_back(moves,moves+size);
            return;
        }
        for (const auto& path : early) observe(path.data(),int(path.size())/2);
        early.clear();
        if (size>=24) observe(moves,size/2);
    }

    // Look for a slider picking up a series of stationary defenders.
    // Only the actual observed prefix is replayed. A shortened lap can
    // be more useful than the most frequent, unbroken flight sequence.
    Cycle sweep;
    void collect(const Move* moves, int n) {
        if (!root || n<36) return;
        int last[MaxTrace/2], captures[MaxTrace/2];
        Bits still = root->side[Defend];
        auto reply = [moves](int i) { return moves[2*i+1]; };
        int total = 0, at = -1;
        for (int i=0; i<n; ++i) {
            Move a = moves[2*i], d = reply(i);
            // Never count a recaptured block, or a piece that moved
            // away and later came back to its starting square.
            if (still & bit(a.to())) {
                if (raw(a.before)==Rook || raw(a.before)==Bishop) {
                    ++total;
                    at = i;
                }
                still &= ~bit(a.to());
            }
            if (!d.is_drop()) still &= ~bit(d.from());
            last[i] = at;
            captures[i] = total;
        }
        if (total<3) return;
        auto keep = [&](int merit, int period, int pairs) {
            if (merit<=sweep.merit) return;
            sweep.merit = merit;
            sweep.period = period;
            sweep.path.assign(moves,moves+2*pairs);
        };
        // Reward agreement from the start. A few changes of drop
        // timing need not split an otherwise consistent king chase.
        for (int p=8; p<=std::min(96,n/3); ++p) {
            int merit = 0, drops = 0, flights = 0;
            for (int i=0; i<p; ++i) {
                drops += reply(i).is_drop();
                flights += reply(i).before==King;
            }
            for (int i=p; i<n; ++i) {
                auto d = reply(i), old = reply(i-p);
                // The king turned back immediately after the capture.
                // Accept a shortcut only if at least half a lap then
                // matches a later phase of the previous lap.
                if (d!=old && i>=3*p && merit>=p && captures[i]>=3 &&
                    flights*2>=p && last[i]==i && i+p/2<n && d.before==King &&
                    reply(i-1).before==King && d.to()==reply(i-1).from()) {
                    for (int gap=2; gap<=p/2; ++gap) {
                        int k = 0;
                        while (k<=p/2 && reply(i+k)==reply(i+k-p+gap)) ++k;
                        if (k>p/2) {
                            keep(merit+p,p,i+k);
                            break;
                        }
                    }
                }
                merit += d==old ? 1 : -4;
                drops += int(d.is_drop()) - int(old.is_drop());
                flights += int(d.before==King) - int(old.before==King);
                // With repeated interpositions, stop at the last real
                // gain of material, before the next series of drops.
                if (i+1>=3*p && merit>=p && drops*8>=p && flights*2>=p &&
                    captures[i]>=3 && last[i]+2*p>=i) keep(merit,p,last[i]+1);
            }
        }
    }

    // Repeated interpositions can split a long flight sequence into
    // short matching stretches. Keep the prefix through a matching
    // drop and capture even if the next flight changes the circuit.
    // Only use a partial lap here. Longer matches may already have
    // disappeared from the relevant line by the end of the scout.
    void interposition(const Move* moves, int p, int end, int length) {
        if (!root || p<8 || length<6 || length<=blocked.repeats ||
            length*4<p || length*5>4*p) return;
        int flights = 0;
        bool captured = false;
        for (int i=end-length; i<end; ++i) {
            Move d = moves[2*i+1];
            flights += d.before==King;
            if (d.is_drop() && i+1<end &&
                (d.before==Rook || d.before==Bishop || d.before==Lance) &&
                moves[2*i+2].to()==d.to() && moves[2*(i-p)+2].to()==d.to())
                captured = true;
        }
        if (!captured || flights*3<length*2) return;
        blocked.period = p;
        blocked.repeats = length;
        blocked.path.assign(moves,moves+2*end);
    }

    bool sampled = false, early_retry = false, advancing = false;
    enum class Clearance { None, Gradual, Rapid };
    Clearance clearance = Clearance::None;
    bool many_exchanges = false;

    // On a board that is emptying rapidly the next check is unlikely
    // to follow the last one. Count the net removal of pieces across
    // the sampled paths. Discount each repeated move by the same side
    // so a long circuit with a short exchange keeps its usual search.
    Clearance removal_rate() {
        int plies = 0, removed = 0, repeats = 0;
        for (const auto& line : early) {
            plies += int(line.size());
            for (int i=0; i<int(line.size()); ++i) {
                Move m = line[i];
                removed += int(bool(m.capture)) - int(m.is_drop());
                for (int j=i-2; j>=0; j-=2) {
                    if (line[j].code != m.code) continue;
                    ++repeats;
                    break;
                }
            }
        }
        many_exchanges = plies && 4*removed>=plies;
        removed -= repeats;
        if (!plies || 12*removed<plies) return Clearance::None;
        return 8*removed>=plies ? Clearance::Rapid : Clearance::Gradual;
    }

    // An orderly exchange can force many checks before either side
    // has a new move to choose. Predictions can repeat the same exchange
    // even where it is no longer useful. Try the order based on the
    // king's mobility early if no sampled line is getting much deeper.
    bool stalled() const {
        const bool reserve = nonpawn_count(root->hand[Attack])!=0;
        auto delta = [](Move m) { return m.to()-m.from(); };
        for (const auto& line : early) {
            for (int i=0; i+7<int(line.size()); ++i) {
                const Move* m = &line[i];
                if (i&1) {
                    if (!m[0].is_drop() || !m[4].is_drop() || m[4].before!=m[0].before) continue;
                    // Drop a matching sacrifice, let the king take it,
                    // then pick up the block. Or take the block at once,
                    // lose the checker and use the captured piece.
                    auto sacrifice = [&](int j) {
                        return m[j+1].is_drop() && m[j+1].before==m[j].before &&
                               m[j+2].before==King && m[j+2].to()==m[j+1].to() &&
                               m[j+3].to()==m[j].to();
                    };
                    auto exchange = [&](int j) {
                        return m[j+1].to()==m[j].to() && m[j+2].to()==m[j].to() &&
                               m[j+3].is_drop() && m[j+3].before==m[j].before;
                    };
                    if (sacrifice(0) && sacrifice(4)) return true;
                    if (!reserve && exchange(0) && exchange(4)) return true;
                } else if (!reserve && m[1].before==King && !m[0].is_drop() &&
                           m[0].from()!=m[2].to()) {
                    // A slider and king traversing a staircase, or
                    // moving along parallel lines with a fixed rhythm.
                    int k = 2;
                    for (; k<8; ++k) {
                        if (m[k].from()!=m[k-2].to() || m[k].before!=m[k-2].after() ||
                            (k>=4 && delta(m[k])!=delta(m[k-4]))) break;
                    }
                    if (k==8) return true;
                }
            }
        }
        return false;
    }

    // With both hands changing, repeated runs of sideways checks
    // by different golds can still be making progress. Keep the
    // predictions even through a local node cutoff.
    static bool gold_relay(const Move* moves, int n) {
        int check = 0, best = 0, drops = 0, interpositions = 0;
        for (int i=0; i<2*n; i+=2) {
            Move a = moves[i], d = moves[i+1];
            drops += a.is_drop() && a.before!=Pawn;
            interpositions += d.is_drop() && d.before!=Pawn;
            if (i && !a.is_drop() && (a.before==Gold || (a.before>=Tokin && a.before<=ProSilver)) &&
                moves[i-2].from()==a.to() && rank(a.from())==rank(a.to()) &&
                d.before==King && d.from()-d.to()==a.to()-a.from()) {
                best = std::max(best,++check);
            } else check = 0;
        }
        return best>=3 && drops>=3 && interpositions>=3;
    }

    // One side interposes a piece, the other drops the same kind as
    // a sacrifice, then captures the block. When these exchanges end,
    // try solving the first sacrifice of a piece already on the board.
    // Stop before the king takes it. All replies still need a proof.
    void relay_end(const Move* moves, int p, int end, int run, int n) {
        if (!root || p<8 || run<p || end==n) return;
        int trades = 0, flights = 0;
        for (int i=end-p; i<end; ++i) {
            Move d = moves[2*i+1], a = moves[2*i+2];
            flights += d.before==King;
            if (!d.is_drop() || d.before==Pawn || !a.is_drop() || a.before!=d.before)
                continue;
            if (i+2<n && moves[2*i+3].before==King && moves[2*i+3].to()==a.to() &&
                moves[2*i+4].to()==d.to()) ++trades;
        }
        if (trades<2 || trades*5<p || flights*2<p) return;
        for (int i=end; i<std::min(n,end+4); ++i) {
            Move a = moves[2*i], d = moves[2*i+1];
            if (a.is_drop() || d.before!=King) break;
            if (a.from()!=moves[2*i-2].to() || d.to()!=a.to() ||
                raw(a.before)==Bishop || raw(a.before)==Rook) continue;
            ++relay.visits;
            int score = 4*run+2*p+trades;
            if (score<=relay.merit) return;
            relay.path.assign(moves,moves+2*i+1);
            relay.merit = score;
            relay.period = p;
            relay.repeats = run;
            return;
        }
    }

    void observe(const Move* moves, int n) {
        if (root && !route.far) route.observe({moves,std::size_t(2*n)});
        if (root && !gold.tried && n>=48 && 2*n>int(gold.observed.size()) &&
            gold_relay(moves,n)) {
            advancing = true;
            gold.observed.assign(moves,moves+2*n);
        }
        collect(moves,n);
        for (int p=3; p<=std::min(160,n-4); ++p) {
            int run = 0;
            for (int end=p; end<=n; ++end) {
                if (end<n && moves[2*end+1]==moves[2*(end-p)+1]) {
                    ++run;
                    continue;
                }
                const int length = std::exchange(run,0);
                if (length<4) continue;
                interposition(moves,p,end,length);
                relay_end(moves,p,end,length,n);
                const Move* base = moves+2*(end-p);
                int distinct = 0;
                for (int i=0; i<p; ++i) {
                    int j = 0;
                    while (j<i && base[2*i+1]!=base[2*j+1]) ++j;
                    distinct += j==i;
                }
                if (3*distinct<p) continue;
                const Key key = canonical(base,p);
                if (list.size()>=2048 && !indices.contains(key)) continue;
                auto [it, fresh] = indices.try_emplace(key,int(list.size()));
                if (fresh) list.emplace_back();
                auto& c = list[it->second];
                ++c.visits;
                int common = std::min(p,length);
                double merit = std::sqrt(double(length*common))+common*.25-p/70.+end*.01;
                if (merit<=c.merit) continue;
                c.path.assign(moves,moves+2*end);
                c.merit = merit;
                c.period = p;
                c.repeats = length;
            }
        }
    }

    const Cycle* best() {
        Cycle* result = nullptr;
        double highest = 0;
        for (auto& c : list) {
            double score = c.merit*std::pow(c.visits,.17);
            if (score>highest) {
                highest = score;
                result = &c;
            }
        }
        return result;
    }

    // A king visiting each square of a circuit just once can be
    // chased around it repeatedly by one dragon or horse. Prefer
    // this simple circuit to a composite period containing detours.
    Cycle tour;
    bool follow_tour() {
        if (!root) return false;
        for (const auto& c : list) {
            int p = c.period, n = int(c.path.size())/2;
            if (p<8 || n<2*p || c.visits<2 || c.repeats<p) continue;
            const auto& m = c.path;
            // One different check can mark the end of the chase.
            bool changed = m[2*n-2].from()!=m[2*n-4].to();
            n -= changed;
            if (n<2*p) continue;
            int type = raw(m[2*n-2].before);
            if (type!=Rook && type!=Bishop) continue;
            Bits squares = 0;
            int first = n, pawns = 0, last = 0;
            while (first) {
                Move a = m[2*first-2], d = m[2*first-1];
                if (d.before!=King || a.is_drop() || raw(a.before)!=type ||
                    (first<n && m[2*first].from()!=a.to())) break;
                if (raw(a.capture)==Pawn) {
                    if (!last) last = first;
                    ++pawns;
                }
                if (first>n-p) squares |= bit(d.to());
                --first;
            }
            // No interpositions in this stretch. The pawns gained
            // here can enable new checking drops on subsequent laps.
            if (n-first<2*p || count(squares)!=p || pawns<2 || last<p) continue;
            double score = double(c.repeats)*c.visits;
            if (score<=tour.merit) continue;
            tour = c;
            tour.merit = score;
            if (changed) tour.path.resize(2*last);
        }
        return !tour.path.empty();
    }

    // In a chase involving both families of sliders, a defender
    // shuttling between the same two squares can give a horse time
    // to move one step on every pass.
    static Beam slider_chase(const Cycle& c) {
        int p = c.period, n = int(c.path.size());
        if (p<6 || p>32 || c.visits<2 || 2*c.repeats+1<p) return Beam::Normal;
        // The last observed check can already be a departure from
        // the pattern. Test the preceding full lap of exchanges.
        if (c.repeats>=p && n>=4*p && trades(c.path.data()+n-4*p,p))
            return Beam::Trades;
        bool rook = false, bishop = false, returns = false, drops = false, pair = false;
        int flights = 0, last = None;
        for (int i=n-2*p; i<n; i+=2) {
            Move a = c.path[i], d = c.path[i+1];
            if (a.is_drop() || d.is_drop()) drops = true;
            if (raw(a.before)==Rook) rook = true;
            else if (raw(a.before)==Bishop) bishop = true;
            else return Beam::Normal;
            if (a.after()==Horse) {
                if (last!=None && a.from()!=last && distance(a.to(),last)<=2) pair = true;
                last = a.to();
            }
            if (d.before==King) ++flights;
            else if (d.interposes()) {
                for (int j=n-2*p+1; j<i; j+=2) {
                    Move m = c.path[j];
                    if (m.interposes() && m.after()==d.before &&
                        m.from()==d.to() && m.to()==d.from()) returns = true;
                }
            }
        }
        if (!rook || !bishop || 2*flights<p) return Beam::Normal;
        if (!drops && returns && 2*c.repeats>=p) return Beam::Shuttle;
        // Alternating checks from two nearby horses can advance the
        // pair while rooks keep the king on a short circuit.
        return pair ? Beam::Twin : Beam::Normal;
    }

    // A row of golds or promoted pieces chases the king in the
    // opposite direction. The file of the knight sacrifice changes
    // from lap to lap; replaying a fixed period misses those shifts.
    static bool row_chase(const Cycle& c) {
        if (c.visits<2 || 2*c.repeats<c.period) return false;
        bool block = false, recapture = false;
        int run = 0, longest = 0;
        Bits files = 0;
        for (int i=0; i+1<int(c.path.size()); i+=2) {
            Move a = c.path[i], d = c.path[i+1];
            int step = a.to()-a.from();
            if (!a.is_drop() && table::group[a.before]==Gold && d.before==King &&
                std::abs(step)==1 && d.from()-d.to()==step) ++run;
            else run = 0;
            longest = std::max(longest,run);
            if (d.is_drop() && d.before==Knight) block = true;
            if (a.before==Dragon && a.capture && d.is_drop() && d.before<=Lance)
                recapture = true;
            if (a.is_drop() && a.before==Knight && d.capture &&
                (d.before==Pawn || d.before==Lance)) files |= bit(file(a.to()));
        }
        return block && recapture && longest>=4 && many(files);
    }

    static bool trades(const Move* lap, int period) {
        if (period%2) return false;
        bool rook = false, bishop = false;
        for (int i=0; i<2*period; i+=2) {
            Move a = lap[i], d = lap[i+1];
            int prev = i ? i-2 : 2*period-2;
            if (a.is_drop()==lap[prev].is_drop()) return false;
            if (a.is_drop()) {
                rook |= a.before==Rook;
                bishop |= a.before==Bishop;
                if (!d.is_drop() || a.before<Bishop || d.before<Bishop) return false;
            } else {
                if (a.from()!=lap[prev].to() ||
                    a.to()!=lap[prev+1].to() || !a.capture || !d.capture ||
                    d.before==King || d.to()!=a.to()) return false;
            }
        }
        return rook && bishop;
    }
};

// Each layer covers one check and one reply. Discarding a candidate,
// or selecting just one reply to follow, never enters the proof table.
// Every scout starts at an ordinary, unrestricted game position.
struct Solver::Impl::Chase {
    using Cycle = Trace::Cycle;
    using Beam = Trace::Beam;
    struct Node {
        Board b;
        Move attack{}, reply{};
        int parent = -1, step = 0, cost = 0, insertions = 0;
    };
    struct Candidate {
        Move attack, reply;
        int id, step, cost, rank;
    };
    struct Edge { int id; Move attack; Key key; int next = -1; };
    struct Reference { Move attack, reply; int king, pieces, occupied, knights; };
    // Early in a long chase, fit the sample. Later on, also favour
    // sacrifices that change the set of available checks and replies.
    static constexpr int Late = 252;
    static constexpr int Width = 32;
    static constexpr int MaxBoards = 25'000;
    static constexpr int MaxEdges = 120'000;

    Impl& e;
    const bool wide;
    const Beam beam;
    int period, length, extra_at;
    std::uint64_t end;
    std::vector<Reference> ref;
    std::vector<Node> nodes;
    std::vector<Candidate> options;
    std::vector<Edge> edges;
    std::unordered_map<Key,int> seen;

    static Key key(const Board& b) {
        return b.key ^ Key(b.hand[Attack])*0x5dde51203858256bULL;
    }
    const Reference& expected(int n) const {
        return ref[n<length ? n : length-period+(n-length)%period];
    }
    std::uint64_t work() const { return e.budget.stats.nodes; }
    Value solve(Board& b, Side s, int effort = 0, Strategy mode = Strategy::Solve) {
        auto v = e.raw_value(b,s);
        if (!v.solved() && effort && work()<end)
            return e.scout(b,s,0,mode,int(std::min<std::uint64_t>(effort,end-work())),Inf);
        return v;
    }

    // A proved child offers a cheap chance of settling the other
    // replies as well. Store the result only via normal DFPN.
    bool back(int id, Move attack, int limit) {
        Board& b = nodes[id].b;
        Board after = b;
        after.play(Attack,attack);
        const auto mode = beam==Beam::Trades || beam==Beam::Row ? Strategy::Retry : Strategy::Solve;
        return solve(after,Defend,limit,mode).mate() && solve(b,Attack,8).mate();
    }
    void ascend(int id) {
        while (id && work()<end) {
            auto& n = nodes[id];
            Board& b = nodes[n.parent].b;
            Board after = b;
            after.play(Attack,n.attack);
            if (!solve(after,Defend,500).mate() || !solve(b,Attack,4).mate()) break;
            id = n.parent;
        }
    }

    Chase(Impl& engine, Board root, const Cycle& trace, Beam mode, int allowance)
        : e(engine), wide(mode==Beam::Normal && trace.period>=32), beam(mode),
          period(trace.period), length(int(trace.path.size())/2),
          extra_at(2*length*120/100), end(work()+allowance) {
        if (mode==Beam::Trades) length -= period;
        nodes.reserve(MaxBoards);
        nodes.push_back({root});
        seen.emplace(key(root),0);
        for (int j=0; j<length; ++j) {
            Move a = trace.path[2*j], d = trace.path[2*j+1];
            ref.push_back({a,d,root.king[Defend],count(root.side[Defend]),
                           count(root.occupied),number(root.hand[Attack],Knight)});
            root.play(Attack,a);
            root.play(Defend,d);
        }
    }

    // Follow the observed flight. Permit an intervening sacrifice, a
    // nearby flight or a short shift of phase on the same circuit.
    int align(const Node& cur, Move a, Move d, int king, bool same, int ply, int& next) const {
        const int t = cur.step;
        const auto& want = expected(t);
        int cost = 0;
        next = t+1;
        if (d.to()!=want.reply.to()) {
            if (d.is_drop()) return 500;
            if (d.before!=King && want.reply.before==King) {
                next = t;
                cost = d.capture ? (wide ? 3 : 6) : 8;
                if ((!wide && !d.capture) || cur.insertions>=(wide ? 2 : 1)) cost += 500;
                if (d.capture && a.is_drop() && !same) cost -= 3;
            } else {
                cost = d.before==King ? 7 : 12;
                int dist = distance(king,expected(t+1).king);
                if (king==want.king && cur.insertions<(wide ? 2 : 1)) {
                    cost = wide ? 3 : 6;
                    next = t;
                }
                if (wide && dist) {
                    for (int gap : {2,3}) {
                        if (king!=expected(t+gap).king) continue;
                        next = t+gap;
                        cost = 5;
                        dist = 0;
                        break;
                    }
                    if (dist && ply>=extra_at && t && king==expected(t-1).king) {
                        next = t-1;
                        cost = 4;
                        dist = 0;
                    }
                }
                if (dist>1) cost += 500;
                if (dist && !wide && want.king!=cur.b.king[Defend]) cost += 3;
            }
        }
        return cost + (d.before==King && !same ? 5 : 0);
    }

    static int material(const Board& b) {
        int total = count(b.side[Attack]);
        for (int p=Pawn; p<=Rook; ++p) total += number(b.hand[Attack],p);
        return total;
    }
    int shape(const Board& b, int step, int ply) const {
        if (!wide) return 20*(count(b.side[Defend])-expected(step).pieces);
        if (ply<Late) return 0;
        const Board& start = nodes.front().b;
        return 18*std::max(0,count(start.side[Attack])-count(b.side[Attack])) -
               4*(material(b)-material(start))+4*number(b.hand[Attack],Pawn) +
               2*count((start.side[Attack]&start.pieces[Attack][Rook])&~b.side[Attack]);
    }
    int cost(const Node& cur, Move a, Move d, bool same, int ply, int next, int pending, int drops) const {
        Move m = expected(cur.step).attack;
        int price = cur.cost + pending*(wide ? 4 : 11) + drops + 3*(next==cur.step) +
                    2*(a.after()!=m.after()) + (a.to()!=m.to())*(wide ? 2 : 1);
        if (!wide) {
            bool matching = a.is_drop()==m.is_drop() && (a.is_drop() ? same : a.from()==m.from());
            return price+3*!matching;
        }
        if (a!=m) price += 6;
        if (a.is_drop() && !m.is_drop()) price += 5;
        if (a.capture && a.after()==m.after()) price -= 4;
        if (a.is_drop() && m.is_drop()) price -= 4;
        if (ply>=Late) {
            if (a.is_drop() && d.capture && d.before!=King)
                price -= raw(d.before)<=Lance ? 29 : 11;
            if (a.after()==m.after() && a.to()==m.to()) price -= 6;
        }
        return price;
    }
    // Do not follow checks with a known escape. Among the rest, prefer
    // ones where nearly every side variation has already been settled.
    bool follow(int id, Board& b, Move a, int ply, bool same) {
        const auto& cur = nodes[id];
        struct Option { Move d; int price, next; };
        Option moves[MaxMoves];
        MoveList replies;
        b.generate(Defend,replies);
        int n = 0, floor = 100, pending = 0, drops = 0;
        auto connect = [&](Key target) {
            if (!wide && edges.size()<MaxEdges) edges.push_back({id,a,target});
        };
        for (Move d : replies) {
            Board pos = b;
            pos.play(Defend,d);
            const auto k = key(pos);
            bool reached = seen.contains(k);
            auto v = solve(pos,Attack);
            if (v.nomate()) return false;
            if (v.mate()) continue;
            if (reached) connect(k);
            int next;
            int price = align(cur,a,d,pos.king[Defend],same,ply,next);
            const bool block = d.is_drop() && d.to()!=expected(cur.step).reply.to();
            if (!block) {
                int quota = wide ? (price>100 ? 22 : price>0 ? 18 : 2)
                                 : (price>100 ? 80 : price>0 ? 160 : 4);
                v = solve(pos,Attack,quota);
                if (v.nomate()) return false;
                if (v.mate()) continue;
            }
            if (block) ++drops;
            else if (++pending>6) return false;
            if (!reached && price<100) {
                moves[n++] = {d,price,next};
                floor = std::min(floor,price);
            }
        }
        if (!n && !pending) return solve(b,Defend,500).mate();
        for (int i=0; i<n && options.size()<32768; ++i) {
            auto [d,price,next] = moves[i];
            if (price>floor+(wide ? 6 : 0)) continue;
            Board pos = b;
            pos.play(Defend,d);
            connect(key(pos));
            int score = price+cost(cur,a,d,same,ply,next,std::max(0,pending-1),drops);
            options.push_back({a,d,id,next,score,score+shape(pos,next,ply)});
        }
        return false;
    }

    static int horse_gap(const Board& b) {
        Bits both = b.pieces[Attack][Bishop] & b.pieces[Attack][King];
        if (!many(both)) return 9;
        int a = pop(both);
        return distance(a,first(both));
    }

    void offer(int id, Move a, Move d, const Board& b, int step, int score) {
        const auto k = key(b);
        if (edges.size()<MaxEdges) edges.push_back({id,a,k});
        if (!seen.contains(k) && options.size()<32768)
            options.push_back({a,d,id,step,score,score});
    }

    // In a slider chase, try changing which slider gives check
    // or where it lands. Use the observed reply to build candidates
    // cheaply. Only the later, unrestricted DFPN may prove a check.
    void follow_replies(int id, int ply) {
        const auto& cur = nodes[id];
        const auto& want = expected(cur.step);
        MoveList checks, replies;
        e.budget.visit(ply);
        cur.b.generate(Attack,checks);
        for (Move a : checks) {
            if (work()>=end) break;
            if (a!=want.attack && (a.is_drop() || want.attack.is_drop() ||
                                   a.after()!=want.attack.after())) continue;
            e.budget.visit(ply+1);
            Board b = cur.b;
            b.play(Attack,a);
            b.generate(Defend,replies);
            Move d = replies.find(want.reply.code);
            if (!d) continue;
            b.play(Defend,d);
            if (beam==Beam::Twin && a.after()==Horse && horse_gap(b)>2) continue;
            offer(id,a,d,b,cur.step+1,cur.cost+2*(a!=want.attack));
        }
    }

    // When a rook and bishop keep changing hands, an extra check can
    // move a defender off its post for one exchange. Look for a reversal
    // of the last recapture or of an earlier check/interposition pair.
    bool interruption(int id, Move a, Move d, int home) const {
        auto reverse = [](Move x, Move y) {
            return !x.is_drop() && x.from()==y.to() && x.to()==y.from();
        };
        if (d.capture || d.is_drop()) return false;
        if (nodes[id].b.king[Defend]==home) {
            if (a.capture || !d.interposes() || distance(d.from(),d.to())>1) return false;
            if (nodes[id].step>=2 && reverse(expected(nodes[id].step-2).reply,d)) return true;
            for (int i=0; i<2*period && id; ++i,id=nodes[id].parent)
                if (reverse(nodes[id].attack,a) && reverse(nodes[id].reply,d)) return true;
            return false;
        }
        if (d.before!=King) return distance(d.from(),d.to())==1;
        if (d.to()!=home) return false;
        // The king has taken the checking piece instead of a recapture
        // by the displaced defender. Restore a slider used just before it.
        while (id && nodes[id].reply.before!=King) id = nodes[id].parent;
        for (int i=0; i<3 && id; ++i) {
            id = nodes[id].parent;
            if (reverse(nodes[id].attack,a)) return true;
        }
        return false;
    }

    void follow_trades(int id, int ply) {
        const auto& cur = nodes[id];
        const auto& want = expected(cur.step);
        int home = ref[length-period].king;
        MoveList checks, replies;
        e.budget.visit(ply);
        cur.b.generate(Attack,checks);
        for (Move a : checks) {
            if (work()>=end) break;
            int step = cur.step;
            bool extra = false;
            if (a!=want.attack) {
                if (step<length-period) continue;
                if (a.is_drop()) {
                    // A short excursion may return at a different
                    // point in the exchange sequence.
                    if (!cur.insertions) continue;
                    step = length-period;
                    while (step<length && ref[step].attack!=a) ++step;
                    if (step==length) continue;
                } else {
                    if ((a.before!=Horse && a.before!=Dragon) || cur.insertions>=2 ||
                        (cur.b.king[Defend]==home && want.attack.is_drop())) continue;
                    extra = true;
                }
            }
            e.budget.visit(ply+1);
            Board after = cur.b;
            after.play(Attack,a);
            after.generate(Defend,replies);
            for (Move d : replies) {
                int next = step+1, turns = cur.cost;
                if (extra) {
                    if (!interruption(id,a,d,home)) continue;
                    next = step;
                } else if (d!=expected(step).reply) {
                    if (!cur.insertions || d.before!=King || !d.capture ||
                        d.to()!=expected(step).reply.to()) continue;
                    ++turns;
                }
                Board b = after;
                b.play(Defend,d);
                offer(id,a,d,b,next,turns);
            }
        }
    }

    // Try breaking out by giving up a promoted slider next to the king
    // while another of the same kind is in hand. Prefer the positions
    // after the most material gains and excursions. No presumed reply
    // is forced: prove every evasion from the actual position.
    void finish_trades() {
        std::pair<int,int> best{};
        std::vector<std::pair<int,Move>> checks;
        for (int i=0; i<int(nodes.size()) && work()<end; ++i) {
            const auto& n = nodes[i];
            const Board& b = n.b;
            std::pair rank{number(b.hand[Attack],Pawn),n.cost};
            if (rank<best || b.king[Defend]!=ref[length-period].king ||
                n.insertions || !expected(n.step).attack.is_drop()) continue;
            MoveList moves;
            e.budget.visit(0);
            b.generate(Attack,moves);
            for (Move a : moves) {
                if (!a.capture || (a.before!=Horse && a.before!=Dragon) ||
                    raw(a.capture)==Pawn || !number(b.hand[Attack],raw(a.before)) ||
                    distance(a.to(),b.king[Defend])!=1 ||
                    (b.attackers(a.to(),Attack,b.occupied^bit(a.from())) & ~bit(a.from()))) continue;
                if (rank>best) checks.clear();
                best = rank;
                checks.emplace_back(i,a);
            }
        }
        for (auto [id,a] : checks) {
            if (work()>=end) break;
            back(id,a,65'536);
        }
    }

    // Require the same motion relative to the king. The men in a
    // moving row can be different pieces with the same gold moves.
    // Pawns and lances can replace one another as interpositions.
    static bool shifted(Move m, Move sample, int delta) {
        if (m.to()!=sample.to()+delta || rank(m.to())!=rank(sample.to())) return false;
        if (m.is_drop() || sample.is_drop())
            return m.is_drop() && sample.is_drop() &&
                   (m.before==sample.before || (m.before<=Lance && sample.before<=Lance));
        return m.from()==sample.from()+delta && rank(m.from())==rank(sample.from()) &&
               m.promotes()==sample.promotes() &&
               (m.before==sample.before ||
                (table::group[m.before]==Gold && table::group[sample.before]==Gold));
    }

    bool follows_row(const Node& n, int j, int first_turn) const {
        const auto& r = ref[j];
        const Board& b = n.b;
        int king = b.king[Defend];
        if (n.step<first_turn) return j==n.step && king==r.king;
        if (rank(king)!=rank(r.king) || count(b.occupied)!=r.occupied ||
            number(b.hand[Attack],Knight)!=r.knights) return false;
        // Keep the lance and rook at the ends of the row anchored.
        // Align the intervening king flights and knight sacrifices.
        int delta = king-r.king;
        if (delta && (r.attack.is_drop() ? r.attack.before!=Knight :
                     (r.attack.before==Lance || r.attack.before==Rook))) return false;
        // A dragon can arrive from either end to collect a blocker.
        if (r.attack.before==Dragon) return true;
        return j && shifted(n.reply,ref[j-1].reply,delta) &&
                    shifted(n.attack,ref[j-1].attack,delta);
    }

    Value follow_row() {
        int first_turn = 0;
        while (first_turn<length && !(ref[first_turn].reply.is_drop() &&
               ref[first_turn].reply.before==Knight)) ++first_turn;
        std::vector<int> near, pairs;
        // Until the first knight interposition, follow the observed
        // line with all matching drops. Then translate the observed
        // pairs along the rank. Keep multiple incoming edges even when
        // a position was first reached in a much shorter variation.
        for (int i=0; i<int(nodes.size()) && int(nodes.size())<MaxBoards && work()<end; ++i) {
            const Node& n = nodes[i];
            const auto& b = n.b;
            int ply = 2*n.step, king = b.king[Defend];
            if (ply>=MaxPly-2) continue;
            near.clear();
            for (int j=0; j<length; ++j)
                if (follows_row(n,j,first_turn)) near.push_back(j);
            MoveList checks, replies;
            e.budget.visit(ply);
            b.generate(Attack,checks);
            for (Move a : checks) {
                pairs.clear();
                for (int j : near)
                    if (shifted(a,ref[j].attack,king-ref[j].king)) pairs.push_back(j);
                if (pairs.empty()) continue;
                Board after = b;
                after.play(Attack,a);
                e.budget.visit(ply+1);
                after.generate(Defend,replies);
                for (Move d : replies) {
                    if (std::none_of(pairs.begin(),pairs.end(),[&](int j) {
                        return shifted(d,ref[j].reply,king-ref[j].king);
                    })) continue;
                    Board next = after;
                    next.play(Defend,d);
                    auto k = key(next);
                    if (edges.size()<MaxEdges) edges.push_back({i,a,k});
                    int id = int(nodes.size());
                    if (id<MaxBoards && seen.emplace(k,id).second)
                        nodes.push_back({next,a,d,i,n.step+1});
                }
            }
        }

        // A vertical check can break the row when the king has reached
        // the penultimate file and the dragon controls the opposite
        // edge. Try it after accumulating two non-pawn pieces in hand.
        for (int i=1; i<int(nodes.size()) && work()<end; ++i) {
            auto& n = nodes[i];
            auto& b = n.b;
            int king = b.king[Defend];
            if (n.reply.before!=King || std::abs(file(king)-4)!=3 ||
                nonpawn_count(b.hand[Attack])<2) continue;
            Bits rooks = b.pieces[Attack][Rook] & table::files[file(king)<4 ? 8 : 0];
            bool far = false;
            while (rooks) far |= b.at(pop(rooks))==Dragon;
            if (!far) continue;
            e.budget.visit(0);
            MoveList checks;
            b.generate(Attack,checks);
            for (Move m : checks)
                if (!m.is_drop() && table::group[m.before]==Gold && file(m.from())==file(m.to()) &&
                    distance(m.to(),king)==1) back(i,m,32'768);
        }
        return propagate();
    }

    void extend(int id, int ply) {
        Board& b = nodes[id].b;
        auto v = solve(b,Attack,wide ? 5 : 8);
        if (v.solved()) {
            if (v.mate()) ascend(id);
            return;
        }
        const Move hint = expected(nodes[id].step).attack;
        e.budget.visit(ply);
        MoveList checks;
        b.generate(Attack,checks);
        for (Move a : checks) {
            if (work()>=end) break;
            bool same = a.after()==hint.after() || raw(a.before)==raw(hint.before);
            if (a.is_drop()) {
                if (!(beam==Beam::Tour && a.before==Pawn) &&
                    (hint.is_drop() ? a.before!=hint.before : a.before==Pawn)) continue;
            } else if (!same || hint.is_drop()) continue;
            e.budget.visit(ply+1);
            Board after = b;
            after.play(Attack,a);
            auto response = solve(after,Defend);
            if (response.mate() || (!response.solved() && follow(id,after,a,ply,same))) {
                if (solve(b,Attack,4).mate()) ascend(id);
                break;
            }
        }
    }

    static Key hash(Bits b) { return Key(b)*0x773ae8fb7ab9c413ULL ^ Key(b>>64); }
    static Bits defenders(const Board& b) { return b.side[Defend]&~bit(b.king[Defend]); }
    Board position(const Candidate& x) const {
        Board b = nodes[x.id].b;
        b.play(Attack,x.attack);
        b.play(Defend,x.reply);
        return b;
    }
    void keep(const Candidate& x, const Board& b, int points) {
        int prev = x.step==nodes[x.id].step ? nodes[x.id].insertions+1 : 0;
        seen[key(b)] = int(nodes.size());
        nodes.push_back({b,x.attack,x.reply,x.id,x.step,points,prev});
    }

    // On the longer circuits retain a second set of options. Include
    // displaced defenders and sacrifices, even if they scored poorly
    // against the template. Count close relations against this quota.
    void diversify(int base) {
        const auto& root = nodes[0].b;
        std::unordered_map<Key,int> used;
        auto group = [&](const Board& b) -> int& {
            return used[hash(defenders(b)&~root.side[Defend])+10007*count(defenders(b))];
        };
        for (int i=base; i<int(nodes.size()); ++i) ++group(nodes[i].b);
        std::unordered_set<Key> local;
        std::vector<std::pair<int,int>> order;
        for (int i=0; i<int(options.size()); ++i) {
            Board b = position(options[i]);
            if (seen.contains(key(b)) || !local.insert(key(b)).second) continue;
            int lost = count(root.side[Attack])-count(b.side[Attack]);
            if (lost>1) continue;
            int k = group(b)++;
            if (k>=8) continue;
            int gain = count(root.side[Defend])-count(b.side[Defend]);
            int active = count(b.pieces[Defend][Gold]&~root.pieces[Defend][Gold]);
            int score = options[i].rank+5*k-25*gain-22*active+20*lost;
            order.emplace_back(score,i);
        }
        std::sort(order.begin(),order.end());
        for (auto [score,i] : order) {
            const auto& x = options[i];
            keep(x,position(x),std::min(x.cost,options.front().cost+48));
            if (int(nodes.size())==base+2*Width) break;
        }
    }

    void select(int ply) {
        int base = int(nodes.size());
        std::stable_sort(options.begin(),options.end(),[](auto& a, auto& b) {
            return a.rank<b.rank;
        });
        std::unordered_set<Key> groups;
        std::vector<int> deferred;
        auto choose = [&](int i, bool unique) {
            const auto& x = options[i];
            if (solve(nodes[x.id].b,Attack).solved()) return;
            Board b = position(x);
            if (seen.contains(key(b)) || x.rank>options.front().rank+2048) return;
            if (unique && (wide || int(nodes.size())>=base+8)) {
                Bits pieces = defenders(b);
                Key k = wide ? hash(pieces&nodes[0].b.side[Defend])+x.step*0x9e65a104fd6a3bceULL
                             : hash(pieces);
                if (!groups.insert(k).second) {
                    deferred.push_back(i);
                    return;
                }
            }
            keep(x,b,x.cost);
        };
        for (int i=0; i<int(options.size()) && int(nodes.size())<base+Width; ++i)
            choose(i,true);
        for (int i : deferred) {
            if (int(nodes.size())==base+Width) break;
            choose(i,false);
        }
        if (wide && ply>=extra_at && int(nodes.size())==base+Width) diversify(base);
    }
    // A capture followed by both players retracing their move can
    // mark progress in an otherwise cyclic chase. Prefer the turn
    // that supported the largest number of subsequent candidates.
    std::vector<Move> turning_point() {
        auto backtrack = [](Move x, Move y) {
            return !x.is_drop() && !y.is_drop() && x.from()==y.to() && y.from()==x.to();
        };
        std::vector<int> weight(nodes.size(),1);
        int aim = 0, best = 0;
        for (int i=int(nodes.size())-1; i>0; --i) {
            auto& n = nodes[i];
            auto& prev = nodes[n.parent];
            weight[n.parent] += weight[i];
            if (prev.attack.capture && backtrack(prev.attack,n.attack) &&
                backtrack(prev.reply,n.reply) && weight[i]>=best) {
                aim = n.parent;
                best = weight[i];
            }
        }
        return sequence(aim);
    }

    // A moving block can sometimes precede a drop. Prefer checking
    // with the horse first if the two pairs of moves commute.
    bool horse_first(const Node& x, const Node& y) {
        if (x.step<=length || !x.reply.is_drop() || !y.reply.interposes() ||
            y.attack.after()!=Horse || work()>=end) return false;
        Board b = nodes[x.parent].b;
        e.budget.visit(0);
        MoveList legal;
        Side s = Attack;
        for (Move m : {y.attack,y.reply,x.attack,x.reply}) {
            b.generate(s,legal);
            Move actual = legal.find(m.code);
            if (!actual || actual.before!=m.before || actual.capture!=m.capture) return false;
            b.play(s,actual);
            s = other(s);
        }
        return b.hand[Attack]==y.b.hand[Attack] && b.hand[Defend]==y.b.hand[Defend] &&
               !std::memcmp(b.cell,y.b.cell,sizeof(b.cell));
    }

    std::vector<Move> sequence(int aim) {
        std::vector<Move> path;
        while (aim) {
            const auto& y = nodes[aim];
            aim = y.parent;
            if (beam==Beam::Twin && aim && horse_first(nodes[aim],y)) {
                path.push_back(nodes[aim].reply);
                path.push_back(nodes[aim].attack);
                aim = nodes[aim].parent;
            }
            path.push_back(y.reply);
            path.push_back(y.attack);
        }
        std::reverse(path.begin(),path.end());
        return path;
    }

    // Find the longest return to an ancestor with one opposing pawn
    // removed from the board and added to the attacker's hand. With
    // two horses, start after the observed setup and prefer keeping
    // the pair together at the end of the excursion.
    // A key match only proposes moves. It never proves a repetition.
    std::vector<Move> pawn_return() {
        int aim = 0, best = 3*period;
        const int size = int(nodes.size());
        const bool twin = beam==Beam::Twin;
        for (int i=1; i<size && work()<end; ++i) {
            const auto& b = nodes[i].b;
            if (!number(b.hand[Attack],Pawn)) continue;
            e.budget.visit(0);
            int span = 0;
            for (int j=nodes[i].parent; j>0; j=nodes[j].parent) {
                if (twin && nodes[j].step<length) break;
                if (++span<best) continue;
                const auto& q = nodes[j].b;
                if (b.hand[Attack]!=q.hand[Attack]+unit(Pawn)) continue;
                Bits missing = b.occupied ^ q.occupied;
                if (!missing || many(missing)) continue;
                int sq = first(missing);
                if (q.cell[sq]!=piece(Defend,Pawn) ||
                    b.key!=(q.key^table::zobrist[piece(Defend,Pawn)][sq])) continue;
                best = span;
                aim = i;
            }
        }
        if (!aim) return {};
        int next = aim;
        for (int i=aim+1; i<size; ++i) {
            if (nodes[i].parent!=aim) continue;
            if (next==aim || horse_gap(nodes[i].b)<horse_gap(nodes[next].b)) next = i;
            if (!twin) break;
        }
        return sequence(next);
    }

    // Alternate endings can meet after different numbers of plies.
    // Walk all incoming edges of a proven position, re-solving every
    // defence at the source. No score or move is copied along an edge.
    Value propagate() {
        std::vector<int> head(nodes.size(),-1), stack;
        for (std::size_t i=0; i<edges.size(); ++i) {
            auto& edge = edges[i];
            auto it = seen.find(edge.key);
            if (it!=seen.end() && it->second)
                edge.next = std::exchange(head[it->second],int(i));
        }
        // Trading a pawn can lead to another lap before the positions
        // meet. Spend more of the allowance on checking these edges.
        const bool tour = beam==Beam::Tour;
        const bool trades = beam==Beam::Trades;
        const bool row = beam==Beam::Row;
        const auto cutoff = tour ? end : work()+3*(end-work())/4;
        enum : unsigned char { New, Won, Lost };
        std::vector<unsigned char> status(nodes.size());
        auto& root = nodes[0].b;
        for (int pass=0, effort=row ? 1 : trades ? 8 : tour ? 1200 : 125; pass<4; ++pass, effort*=4) {
            for (int i=int(nodes.size())-1; i>0 && work()<cutoff; --i) {
                if (status[i]) continue;
                if (row && !pass && nonpawn_count(nodes[i].b.hand[Attack])<2) continue;
                auto v = solve(nodes[i].b,Attack,int(std::min<std::uint64_t>(effort,cutoff-work())));
                if (v.nomate()) status[i] = Lost;
                if (!v.mate()) continue;
                stack.push_back(i);
                while (!stack.empty() && work()<end) {
                    int j = stack.back();
                    stack.pop_back();
                    if (status[j]==Won) continue;
                    status[j] = Won;
                    for (int k=head[j]; k>=0; k=edges[k].next) {
                        auto& edge = edges[k];
                        int id = edge.id;
                        if (status[id]==Won) continue;
                        auto u = solve(nodes[id].b,Attack);
                        if (u.nomate()) continue;
                        int limit = tour ? 32'768 : 2048;
                        if (trades) limit = edge.attack.is_drop() || edge.attack.capture
                                            ? 131'072 : 32'768;
                        // A dragon check usually needs several different
                        // interposition branches to be proved together.
                        if (row) limit = edge.attack.before==Dragon ? 131'072 : 8192;
                        if (!u.mate() && !back(id,edge.attack,limit)) continue;
                        if (!id && trades) return solve(root,Attack);
                        if (id) stack.push_back(id);
                    }
                }
                if (auto u=solve(root,Attack); u.solved()) return u;
            }
        }
        return solve(root,Attack,int(end-work()));
    }

    Value run() {
        if (beam==Beam::Row) return follow_row();
        int base = 0;
        auto& root = nodes[0].b;
        int depth = wide ? 4*length : 1300;
        const bool sliders = beam==Beam::Shuttle || beam==Beam::Twin;
        for (int ply=0; ply<depth && work()<end; ply+=2) {
            int last = int(nodes.size());
            if (base==last || last>MaxBoards-2*Width) break;
            options.clear();
            for (int id=base; id<last && work()<end; ++id) {
                if (beam==Beam::Trades) follow_trades(id,ply);
                else if (sliders) follow_replies(id,ply);
                else extend(id,ply);
            }
            if (auto u=solve(root,Attack); u.solved()) return u;
            select(ply);
            base = last;
        }

        if (work()>=end) return solve(root,Attack);
        if (beam==Beam::Trades) {
            finish_trades();
            if (work()>=end) return solve(root,Attack);
        }
        if (!wide && !sliders) return propagate();
        auto moves = wide ? turning_point() : pawn_return();
        if (work()>=end) return solve(root,Attack);
        if (!wide && moves.empty()) return propagate();
        e.budget.stats.cycle_hint = int(moves.size());
        if (!moves.empty()) {
            e.seed_line(root,Attack,moves,wide ? Hint::Projection : Hint::Excursion);
            return solve(root,Attack,8);
        }
        return solve(root,Attack);
    }
};

void Solver::Impl::observe_cycle(int ply) {
    auto& t = *trace;
    auto elapsed = budget.stats.nodes-t.base;
    if (t.file_sample && !t.selected && !t.drop_probe && ply>=12 && elapsed<Trace::Sample &&
        t.file_approaches.size()<6) {
        auto path = std::span(patterns.path,std::min(72,ply));
        auto line = lance_file(*t.root,path,t.extended.period,t.file_approaches,budget);
        if (!line.empty()) {
            t.selected = &t.extended;
            t.lance_file_found = t.long_cycle = true;
            t.extended.path = std::move(line);
            t.replay = int(t.extended.path.size());
            throw Stop{"cycle"};
        }
    }
    if (t.root && !t.selected && !t.drop_probe && ply>=12 && elapsed<4'000'000 &&
        t.rook_approaches.size()<12 && number(t.root->hand[Attack],Rook) &&
        many(t.root->pieces[Attack][Bishop] & t.root->pieces[Attack][King])) {
        auto path = std::span(patterns.path,std::min(64,ply));
        auto line = rook_return(*t.root,path,t.extended.period,t.rook_approaches,budget);
        if (!line.empty()) {
            t.selected = &t.extended;
            t.returning = t.long_cycle = true;
            t.extended.path = std::move(line);
            t.replay = int(t.extended.path.size())-1;
            throw Stop{"cycle"};
        }
    }
    // A bishop can make one excursion to capture a pawn before the
    // usual repeated sequence has appeared in the search at all.
    if (t.root && !t.early_retry && !t.first_depth && elapsed<Trace::Sample &&
        ply>=26 && t.diagonal_approaches.size()<8 && count(t.root->pieces[Defend][Gold])>=5 &&
        (!t.drop_probe || (!(ply&1) && ply<=160))) {
        auto path = std::span(patterns.path,std::min(160,ply));
        if (t.drop_probe) {
            // A long legal line may coexist with a much shorter win.
            // Even projecting the candidate now would move the table
            // growth and sampling thresholds during this probe.
            if (new_diagonal(path,t.diagonal_approaches))
                t.deferred.emplace_back(path.begin(),path.end());
            return;
        }
        auto line = diagonal_cycle(*t.root,path,t.extended.period,t.diagonal_approaches,budget);
        if (!line.empty()) {
            t.selected = &t.extended;
            t.diagonal_found = t.long_cycle = true;
            t.extended.path = std::move(line);
            t.replay = int(t.extended.path.size());
            throw Stop{"cycle"};
        }
    }
    if (t.drop_probe) return;
    // A first scout can stall on the approach to the lance exchanges.
    // Follow the retry just long enough to see a second lance drop.
    if (!t.first_depth && ply>=16 && elapsed>=Trace::Early && elapsed<Trace::Sample &&
        t.can_exchange()) {
        auto prefix = std::span(patterns.path,std::min(ply,Trace::MaxTrace));
        auto line = lance_cycle(*t.root,prefix,t.extended.period,t.lance_approaches,budget);
        if (!line.empty()) {
            t.selected = &t.extended;
            t.lance_found = t.long_cycle = true;
            t.extended.path = std::move(line);
            t.replay = int(t.extended.path.size());
            throw Stop{"cycle"};
        }
    }
    if (t.early_retry) {
        if (elapsed>=Trace::Sample) trace = nullptr;
        return;
    }
    // When an orderly chase is still making progress, give it most
    // of the first scout. Record only new depth milestones. A path
    // that advances by several more laps is worth solving backwards.
    if (t.first_depth) {
        auto& peak = t.extended;
        if (elapsed<3'000'000) {
            if (ply>=t.threshold) {
                t.threshold = sample_depth = ply+12;
                if (ply<=Trace::MaxTrace) peak.path.assign(patterns.path,patterns.path+ply);
            }
            return;
        }
        trace = nullptr;
        if (int(peak.path.size())>=t.first_depth+6*peak.period) {
            t.selected = &peak;
            t.replay = int(peak.path.size());
            throw Stop{"cycle"};
        }
        return;
    }
    if (t.root && !t.sampled && number(t.root->hand[Attack],Pawn)>=2) {
        t.pawns.observe(*t.root,{patterns.path,std::size_t(std::min(ply,Trace::MaxTrace))});
        if (!t.pawns.entry.empty() && elapsed>=Trace::Early) {
            t.selected = &t.extended;
            t.circuit = Circuit::RookChase;
            throw Stop{"cycle"};
        }
    }
    if (t.root && !t.sampled && elapsed>=Trace::Early) {
        t.sampled = true;
        // A pawn restored by a rook exchange can start a longer circuit
        // even before any sample has visited the same position twice.
        t.extended.path = pawn_row(*t.root,t.early,t.extended.period,budget);
        if (!t.extended.path.empty()) {
            t.selected = &t.extended;
            t.replay = int(t.extended.path.size());
            t.long_cycle = true;
            throw Stop{"cycle"};
        }
        if (budget.stats.depth<96 && t.stalled()) {
            if (!t.root->hand[Attack] && !history.watch &&
                t.removal_rate()==Trace::Clearance::Rapid)
                t.clearance = Trace::Clearance::Rapid;
            else t.early_retry = true;
            throw Stop{"cycle"};
        }
    }
    // sample() consumes the saved paths at Scan. Test them just once,
    // before looking for longer cycles. An empty initial attacking hand
    // makes the captures a useful estimate of how much is changing.
    if (t.root && !t.root->hand[Attack] && elapsed>=Trace::Scan && !t.early.empty() &&
        budget.stats.depth<160 && !history.watch) {
        t.clearance = t.removal_rate();
        if (t.clearance==Trace::Clearance::Rapid) throw Stop{"cycle"};
    }
    if (elapsed<Trace::Sample) {
        if (t.root && ply>=16 && elapsed>=Trace::Early) {
            auto prefix = std::span(patterns.path,std::min(ply,Trace::MaxTrace));
            // Only build a route once we see a block on the square
            // vacated by a defender capturing the promoted knight.
            std::vector<Move> line;
            if (!t.knight_period)
                line = knight_blocks(*t.root,prefix,t.knight_period,budget);
            if (!line.empty()) {
                t.extended.period = t.knight_period;
                t.knight_blocks_found = true;
            } else line = knight_circuit(*t.root,prefix,t.extended.period,budget);
            if (!line.empty()) {
                t.selected = &t.extended;
                t.extended.path = std::move(line);
                t.replay = int(t.extended.path.size());
                t.long_cycle = true;
                throw Stop{"cycle"};
            }
        }
        if (t.root && elapsed>=Trace::Scan) t.transfers(path,patterns.path,std::min(ply,Trace::MaxTrace));
        auto previous = t.gold.observed.size();
        t.sample(patterns.path,ply,elapsed);
        if (t.root && ply>=12 && many(t.root->pieces[Attack][Bishop] & t.root->pieces[Attack][King])) {
            t.shuttle.observe(*t.root,{patterns.path,std::size_t(std::min(ply,Trace::MaxTrace))},
                              t.tried,budget);
            // The first entry can already have given the defence
            // several extra pieces. Collect shorter approaches too.
            if (!t.shuttle.start.empty() && elapsed>=Trace::Sample/3) {
                t.selected = &t.extended;
                t.circuit = Circuit::TwoHorses;
                throw Stop{"cycle"};
            }
        }
        if (t.route.far) {
            // Leave the active path before scouting possible endings.
            t.selected = &t.extended;
            throw Stop{"cycle"};
        }
        if (t.gold.observed.size()>previous) {
            auto line = t.gold.extend(*t.root,t.extended.period,budget);
            if (!line.empty()) {
                t.selected = &t.extended;
                t.extended.path = std::move(line);
                t.replay = int(t.extended.path.size());
                t.long_cycle = true;
                throw Stop{"cycle"};
            }
        }
        sample_depth = t.threshold;
        return;
    }
    trace = nullptr;
    auto c = t.best();
    if (auto x = t.exchange(budget.stats.depth,true)) t.selected = x;
    else if (t.follow_tour()) {
        t.selected = &t.tour;
        t.beam = Trace::Beam::Tour;
    } else if (t.root && c &&
               !(t.extended.path=horse_saw(*t.root,c->path,t.rook_trades,budget)).empty()) {
        t.selected = &t.extended;
        t.extended.period = c->period;
        t.replay = int(t.extended.path.size());
        t.long_cycle = true;
    } else if (t.root && c && Trace::row_chase(*c)) {
        t.selected = c;
        t.beam = Trace::Beam::Row;
    } else if (c && t.promising(*c,budget.stats.depth)) t.selected = c;
    else if (t.root && c && (t.beam=Trace::slider_chase(*c))!=Trace::Beam::Normal)
        t.selected = c;
    else if (t.relay.visits>=2 && 2*int(t.relay.path.size())>=budget.stats.depth) {
        t.selected = &t.relay;
        t.replay = int(t.relay.path.size());
    } else if (auto x = t.exchange(budget.stats.depth)) t.selected = x;
    else if (!t.sweep.path.empty()) {
        t.selected = &t.sweep;
        t.replay = int(t.sweep.path.size());
    } else if (2*int(t.blocked.path.size())>=budget.stats.depth && t.blocked.repeats) {
        t.selected = &t.blocked;
        t.replay = int(t.blocked.path.size());
    } else if (t.root && c && c->period>=8 && c->repeats>=3*c->period &&
               budget.stats.depth+6*c->period<=Trace::MaxTrace) {
        t.first_depth = budget.stats.depth;
        t.extended.period = c->period;
        trace = &t;
        return;
    }
    if (t.selected) {
        // Unwind the original scout with its path and budget restored.
        throw Stop{"cycle"};
    }
}

Value Solver::Impl::cycle_scout(Board& b, bool& retry) {
    auto outer = budget.limits.nodes;
    auto sample = [&](const Board& pos, Trace& t, int quota) {
        struct Clear {
            Trace*& trace;
            ~Clear() { trace = nullptr; }
        } clear{trace};
        if (!t.early_retry) t.base = budget.stats.nodes;
        int required = t.root && !pos.hand[Attack] ? Trace::Scan : Trace::Sample;
        if (!outer || outer>t.base+required) trace = &t;
        sample_depth = t.early_retry ? Trace::MaxTrace : t.threshold;
        try {
            auto mode = t.early_retry || t.drop_probe ? Strategy::Retry : Strategy::Solve;
            return scout(pos,Attack,0,mode,quota,Inf);
        } catch (Stop stop) {
            if (std::string_view(stop.reason)!="cycle") throw;
            if (!t.selected && !t.early_retry && t.clearance!=Trace::Clearance::Rapid) throw;
            return Value::estimate(1,1,0);
        }
    };
    Trace t;
    t.root = &b;
    t.file_sample = horses_and_dragon(b);
    auto v = Value::estimate(1,1,0);
    // Adjacent bishops and a movable screen can predict a long
    // sequence even when the first search never leaves the opening.
    if ((!outer || outer>budget.stats.nodes+Trace::Sample) &&
        many(b.pieces[Attack][Bishop]) &&
        try_nodes(131'072,[&] {
            t.extended.path = parallel_rays(b,t.extended.period,budget);
        }) && !t.extended.path.empty()) {
        t.parallel = t.long_cycle = true;
        t.selected = &t.extended;
        // End on a check. The king's last capture and all alternative
        // replies will be tested together in the search of the finish.
        t.replay = int(t.extended.path.size())-1;
    }
    if (!t.selected && few_slider_drops(b)) {
        // Reuse the existing probe. The opening moves of the exchange
        // may be visible here and absent from the next scout.
        int quota = b.hand[Defend] ? 262'144 : DropProbe;
        if (count(b.pieces[Defend][Gold])>=5) {
            t.drop_probe = true;
            v = sample(b,t,quota);
            t.drop_probe = false;
        } else v = scout(b,Attack,0,Strategy::Retry,quota,Inf);
        if (v.solved()) return v;
        for (const auto& prefix : t.deferred) {
            auto line = extend_diagonal(b,prefix,t.extended.period,budget);
            if (line.empty()) continue;
            t.selected = &t.extended;
            t.diagonal_found = t.long_cycle = true;
            t.extended.path = std::move(line);
            t.replay = int(t.extended.path.size());
            break;
        }
    }
    if (!t.selected) v = sample(b,t,4'000'000);
    if (t.early_retry && t.can_exchange() && file(b.king[Defend])<=4) {
        retry = false;
        budget.stats.early_retry = true;
        v = sample(b,t,8'600'000-int(budget.stats.nodes-t.base));
        if (!t.lance_found) return v;
        t.early_retry = false;
    }
    if (t.circuit!=Circuit::Off) {
        if (try_nodes(2'000'000,[&] {
                t.extended.path = t.circuit==Circuit::TwoHorses ?
                    t.shuttle.extend(*this,b,t.extended.period) :
                    t.pawns.extend(*this,b,t.extended.period);
            }) && !t.extended.path.empty()) {
            t.replay = int(t.extended.path.size());
        } else {
            t.selected = nullptr;
            t.circuit = Circuit::Off;
            v = scout(b,Attack,0,Strategy::Solve,4'000'000-int(budget.stats.nodes-t.base),Inf);
        }
    }
    if (!t.gold.changes.empty()) {
        // A further trip can be legal after a short finish has opened
        // up. In that case stop at the check preceding the last trip.
        // The suffix solver can choose the actual ending from there.
        Board test = b;
        int ply = 0;
        for (auto [from,end] : t.gold.changes) {
            while (ply<end) {
                test.play(ply%2 ? Defend : Attack,t.extended.path[ply]);
                ++ply;
            }
            auto finish = scout(test,Attack,0,Strategy::Solve,1024,Inf);
            if (finish.mate() && finish.len<=16) {
                t.replay = std::max(1,from-1);
                break;
            }
        }
    }
    if (t.route.far) {
        t.selected = nullptr;
        for (auto& end : t.route.extend(b,budget)) {
            // A finishing check breaks the repeated exchange. Use the
            // small-window ordering without its learned check sequence.
            if (!scout(end.board,Defend,0,Strategy::Window,32'768,Inf).mate()) continue;
            // The ending is only a proposal. The fresh search below
            // will rebuild its proof, including every earlier defence.
            t.extended.path = std::move(end.line);
            t.extended.period = t.route.period();
            t.replay = int(t.extended.path.size());
            t.long_cycle = true;
            t.selected = &t.extended;
            break;
        }
    }
    // A fresh table should grow at the same intervals as a search
    // started in this order. Neither the node counter nor its limit
    // changes. Restore the caller's reference point for length queries.
    auto fresh = [&](Strategy mode, int nodes, int width, PN cap = 0) {
        table.reset(bounds.data!=nullptr);
        // No proof from the abandoned table is referenced by this
        // search. Leave room for its displaced winning checks instead.
        archive.clear_records();
        patterns.start(b);
        struct Restore {
            std::uint64_t& anchor;
            std::uint64_t saved;
            ~Restore() { anchor = saved; }
        } restore{budget.origin.nodes,budget.origin.nodes};
        budget.origin.nodes = budget.stats.nodes;
        return scout(b,Attack,0,mode,nodes,Inf,0,width,cap);
    };
    const bool stalled = !t.selected && !t.advancing && !v.solved();
    // Many early captures followed by deep repeated checks, without a
    // usable circuit. A single costly check can conceal a collection of
    // expensive alternatives. Compare more replies and let the smaller
    // siblings contribute more to the estimated disproof cost.
    if (stalled && t.many_exchanges && budget.stats.depth>=256) {
        retry = false;
        auto result = fresh(Strategy::Escape,144'000'000,4,128);
        if (result.nomate()) {
            set_strategy(Strategy::Escape);
            reply_width = 4;
            escape_cap = 128;
        }
        return result;
    }
    // A slow decrease can be the opening of a long circuit. Allow the
    // full first pass to detect it before changing the move ordering.
    if (t.clearance==Trace::Clearance::Rapid ||
        (t.clearance==Trace::Clearance::Gradual && stalled)) {
        retry = false;
        // With many board checks, the first pass can leave large
        // estimates on the sacrifices that start the winning line.
        // Restart in that case, retaining the original resource limits.
        int attackers = count(b.side[Attack]);
        if (attackers>=24) table.reset(bounds.data!=nullptr);
        weigh_flights = 5*attackers>=3*count(b.occupied);
        // Keep comparing two interpositions past the previous retry
        // boundary. A proof still has to cover every legal defence.
        int remaining = (attackers>=24 ? 64'000'000 : 96'000'000)-int(budget.stats.nodes-t.base);
        auto mode = Strategy::Tactical;
        auto v = scout(b,Attack,0,mode,remaining,Inf,0,2);
        if (!v.solved()) {
            // Keep the ordinary order through the first scout. A very
            // shallow search or a long chase can conceal an expensive
            // reply. Let more interpositions compete in either case.
            // At intermediate depths try competing checks locally.
            bool wide = budget.stats.depth<96 || budget.stats.depth>=160;
            budget.stats.wide_retry = wide;
            mode = wide ? Strategy::Escape : Strategy::Rivals;
            weigh_flights = true;
            v = fresh(mode,240'000'000,wide ? 3 : 2,wide ? 512 : 0);
        }
        if (v.nomate()) {
            set_strategy(mode);
            reply_width = mode==Strategy::Escape ? 3 : 2;
            if (mode==Strategy::Escape) escape_cap = 512;
        }
        return v;
    }
    if (t.early_retry) {
        retry = false;
        budget.stats.early_retry = true;
        int remaining = 8'600'000-int(budget.stats.nodes-t.base);
        if (file(b.king[Defend])<=4)
            return scout(b,Attack,0,Strategy::Retry,remaining,Inf);

        // Move enumeration starts at low files. For a king on the
        // opposite wing, rebuild the short prefix in that order too.
        // Account for it inside the same two-scout allowance. Reflection
        // preserves every check, evasion, repetition and hand.
        budget.stats.retry_mirrored = true;
        Board other = b.mirrored();
        table.reset(bounds.data!=nullptr);
        patterns.start(other);
        auto result = scout(other,Attack,0,Strategy::Solve,Trace::Early,Inf);
        if (!result.solved())
            result = scout(other,Attack,0,Strategy::Retry,remaining-Trace::Early,Inf);
        patterns.start(b);
        archive.mirrored = result.solved();
        return result;
    }
    if (!t.selected) {
        if (!v.solved() && t.advancing) {
            retry = false;
        }
        return v;
    }

    // Account for the entire experiment, including re-proving any
    // proposed suffix. The beam starts with a fresh table. A simple
    // material exchange can use the original table throughout.
    const int allowance = t.lance_file_found ? 2'000'000'000 :
        t.returning ? 640'000'000 : t.parallel ? 512'000'000 :
        t.diagonal_found ? 256'000'000 :
        t.lance_found ? 128'000'000 :
        t.circuit==Circuit::RookChase ? 48'000'000 :
        t.circuit==Circuit::TwoHorses ? 24'000'000 : t.tip ? 1'048'576 :
        t.gold.changes.empty() ? 12'000'000 : std::clamp(t.replay*16'384,12'000'000,32'000'000);
    auto start = budget.stats.nodes;
    const bool local = !outer || start+allowance<outer;
    struct Restore {
        Budget& budget;
        std::uint64_t outer, start, origin;
        ~Restore() {
            budget.limits.nodes = outer;
            budget.origin.nodes = origin;
            if (!budget.stats.cycle_nodes) budget.stats.cycle_nodes = budget.stats.nodes-start;
        }
    } restore{budget,outer,start,budget.origin.nodes};
    if (local) budget.limits.nodes = start+allowance;
    auto c = *t.selected;
    // Move enumeration can favour one direction. If we have seen
    // less than one and a half repetitions on a long circuit, let
    // the reverse ordering propose a more advanced template. Transfer
    // only the moves. Proofs are constructed in the original orientation.
    if (!t.replay && t.beam==Trace::Beam::Normal && c.period>=32 &&
        2*c.repeats<3*c.period && (!outer || outer>start+Trace::Sample)) {
        Board other = b.mirrored();
        table.reset(bounds.data!=nullptr);
        patterns.start(other);
        struct Pause {
            bool& enabled;
            bool old;
            ~Pause() { enabled = old; }
        } pause{archive.enabled,std::exchange(archive.enabled,false)};
        Trace second;
        sample(other,second,Trace::Sample+1);
        auto d = second.selected;
        if (d && d->period==c.period && d->merit>c.merit) {
            c = *d;
            t.replay = second.replay;
            for (auto& m : c.path) m = m.mirrored();
        }
    }
    const bool captured = t.selected==&t.sweep || t.selected==&t.blocked;
    if (!t.tip && !captured && t.beam!=Trace::Beam::Row) {
        table.reset(bounds.data!=nullptr);
        patterns.start(b);
        // Grow a fresh table on the same schedule as when this line
        // is supplied directly. Projection visits still count against
        // all limits, but should not shift the first eviction.
        if (t.replay) budget.origin.nodes = budget.stats.nodes;
    }
    try {
        if (t.replay) {
            budget.stats.cycle_hint = t.replay;
            // An exhausted hand often changes which reply matters. Test
            // the endpoint of a projected exchange before its prefix.
            if (!t.tip || scout(*t.tip,Side(t.replay&1),0,Strategy::Escape,524'288,Inf,0,3).mate()) {
                // At a series of matching captures, go straight to the
                // suffix with the warm table. A joint escape test can
                // consume the entire budget before testing that suffix.
                Hint type = t.knight_blocks_found ? Hint::KnightBlocks :
                            t.returning ? Hint::RookReturn :
                            t.lance_file_found ? Hint::LanceFile :
                            t.circuit==Circuit::TwoHorses ? Hint::HorseShuttle :
                            t.circuit==Circuit::RookChase ? Hint::PawnRun :
                            t.long_cycle ? Hint::LongCycle : t.depleted ? Hint::Exhaustion :
                            t.selected==&t.relay ? Hint::Relay :
                            captured ? Hint::Captures : Hint::Projection;
                // The long exchanges of rooks and lances are sensitive to
                // move enumeration. Use the low-file order from both
                // wings, just as in the early retry. The certificate
                // and the reconstructed line are reflected back.
                const bool mirror = (t.returning || t.lance_file_found) && file(b.king[Defend])>4;
                Board initial = mirror ? b.mirrored() : b;
                if (mirror) {
                    patterns.start(initial);
                    for (Move& m : c.path) m = m.mirrored();
                    budget.stats.retry_mirrored = true;
                }
                seed_line(initial,Attack,std::span<const Move>(c.path).first(t.replay),type);
                // A local node limit can unwind a search before undo().
                // Keep the root for subsequent DFPN passes intact.
                auto result = search_root(initial,Attack);
                if (mirror) {
                    patterns.start(b);
                    archive.mirrored = result.solved();
                }
                return result;
            }
        } else {
            Chase trial(*this,b,c,t.beam,allowance-int(budget.stats.nodes-start));
            return trial.run();
        }
    } catch (Stop stop) {
        path.clear();
        if ((t.returning || t.lance_file_found) && budget.stats.retry_mirrored) patterns.start(b);
        if (std::string_view(stop.reason)!="depth" &&
            (!local || std::string_view(stop.reason)!="nodes")) throw;
        if (!t.tip) return Value::estimate(1,1,0);
    }
    // A failed projection keeps the original entries. Deduct the trial
    // from the ordinary first pass, without charging the resumed search
    // to the cycle heuristic.
    budget.limits.nodes = outer;
    budget.stats.cycle_nodes = budget.stats.nodes-start;
    return scout(b,Attack,0,Strategy::Solve,4'000'000-Trace::Sample-int(budget.stats.cycle_nodes),Inf);
}
}  // namespace tsume
