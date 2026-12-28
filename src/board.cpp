#include "board.hpp"

#include <array>
#include <charconv>
#include <cctype>
#include <mutex>
#include <sstream>

#ifdef __BMI2__
#include <immintrin.h>
#endif

namespace tsume {
namespace table {
Bits step[32][81], range[32][81], between[81][81];
Bits ortho[81], diag[81], forward[2][81], files[9], zone[2], valid[32];
Key zobrist[32][81];
std::uint8_t group[16];

namespace {
// One attack mask per subset of the interior squares on each ray.
#ifdef __BMI2__
alignas(64) Bits rays[16384];
#else
// On each rank keep the origin among the seven contiguous interior
// bits. For each interior origin this adds 64 redundant entries.
alignas(64) Bits rays[16384 + 9*7*64];
#endif
struct Line {
    Bits mask;
#ifdef __BMI2__
    std::uint64_t folded;
    Bits* lookup;
#else
    std::uint64_t multiplier;
    unsigned offset, shift;
#endif

    static Bits walk(int s, int xstep, int ystep, Bits occ) {
        Bits v = 0;
        for (int x = file(s)+xstep, y = rank(s)+ystep;
             unsigned(x) < 9 && unsigned(y) < 9; x += xstep, y += ystep) {
            Bits b = bit(square(x,y));
            v |= b;
            if (occ & b) break;
        }
        return v;
    }
    unsigned index(Bits occ) const {
        occ &= mask;
#ifdef __BMI2__
        return _pext_u64(std::uint64_t(occ) | std::uint64_t(occ >> 64), folded);
#else
        auto bits = std::uint64_t(occ) | std::uint64_t(occ >> 64);
        return unsigned((std::rotr(bits,9)*multiplier) >> shift);
#endif
    }
    void init(int s, int x, int y, unsigned& next) {
        for (int d : {-1, 1}) {
            Bits ray = walk(s, d*x, d*y, 0);
            while (ray) {
                int t = pop(ray);
                if (walk(t, d*x,d*y,0)) mask |= bit(t);
            }
        }
#ifdef __BMI2__
        folded = std::uint64_t(mask) | std::uint64_t(mask >> 64);
        assert(count(mask) <= 7 && std::popcount(folded) == count(mask));
        lookup = rays + next;
#else
        if (!y && file(s)>0 && file(s)<8) mask |= bit(s);
        // File and diagonal interiors lie in ranks 2..8. Rotate the
        // folded mask so their bit positions increase by 8, 9 or 10
        // (twice that across the omitted origin).
        auto bits = std::rotr(std::uint64_t(mask) | std::uint64_t(mask >> 64),9);
        assert(count(mask)<=7 && std::popcount(bits)==count(mask));
        shift = 64-std::max(1,count(mask));
        if (!y) multiplier = std::uint64_t(1) << (shift-std::countr_zero(bits));
        else {
            // Align each bit to a different high bit of the product.
            // The stride exceeds the field width, so all cross terms
            // fall at distinct lower positions or overflow the word.
            unsigned i = shift;
            multiplier = 0;
            for (; bits; bits&=bits-1)
                multiplier |= std::uint64_t(1) << (i++-std::countr_zero(bits));
        }
        offset = next;
        Bits* lookup = rays+offset;
#endif
        next += 1u << count(mask);
        assert(next <= std::size(rays));
        bool used[128]{};
        Bits subset = 0;
        do {
            unsigned j = index(subset);
            if (j>=(1u<<count(mask)) || used[j]) throw std::logic_error("non-unique ray index");
            used[j] = true;
            lookup[j] = walk(s,x,y,subset) | walk(s,-x,-y,subset);
            subset = (subset-mask) & mask;
        } while (subset);
    }
    Bits attacks(Bits occ) const {
#ifdef __BMI2__
        return lookup[index(occ)];
#else
        return rays[offset+index(occ)];
#endif
    }
};

Line lines[81][4];
Bits candidates[81][9];
// When testing a destination, access all short-range piece types together.
alignas(64) Bits origins[2][81][King];

void setup() {
    Key seed = 0x6cf435623dd1b923ULL;
    for (auto& row : zobrist) {
        for (auto& v : row) {
            Key k = (seed += 0x9e3779b97f4a7c15ULL);
            k = (k ^ (k >> 30)) * 0xbf58476d1ce4e5b9ULL;
            k = (k ^ (k >> 27)) * 0x94d049bb133111ebULL;
            v = k ^ (k >> 31);
        }
    }
    for (int p = Pawn; p <= Dragon; ++p)
        group[p] = p >= Horse ? King : (p >= Tokin ? Gold : p);
    unsigned next = 0;
    for (int s = 0; s < 81; ++s) {
        files[file(s)] |= bit(s);
        if (rank(s) < 3) zone[Attack] |= bit(s);
        if (rank(s) >= 6) zone[Defend] |= bit(s);
        lines[s][0].init(s,1,0,next);
        lines[s][1].init(s,0,1,next);
        lines[s][2].init(s,1,1,next);
        lines[s][3].init(s,1,-1,next);
        ortho[s] = lines[s][0].attacks(0) | lines[s][1].attacks(0);
        diag[s] = lines[s][2].attacks(0) | lines[s][3].attacks(0);
        for (int t = 0; t < 81; ++t) {
            if (s == t) continue;
            int x = file(t) - file(s), y = rank(t) - rank(s);
            int a = std::abs(x), b = std::abs(y), d = std::max(a,b);
            for (Side c : {Attack, Defend}) {
                int up = c == Attack ? -y : y;
                if (d == 1) {
                    step[piece(c,King)][s] |= bit(t);
                    if (a == b || up == 1) step[piece(c,Silver)][s] |= bit(t);
                    if (up >= 0 || !a) step[piece(c,Gold)][s] |= bit(t);
                    if (up == 1 && !a) step[piece(c,Pawn)][s] |= bit(t);
                }
                if (up == 2 && a == 1) step[piece(c,Knight)][s] |= bit(t);
                if (up > 0 && !a) forward[c][s] |= bit(t);
            }
            if (!x || !y || a == b) {
                for (int i = 1; i < d; ++i)
                    between[s][t] |= bit(s + (t-s)/d*i);
            }
        }
        for (Side c : {Attack, Defend}) {
            for (int p = Pawn; p <= Dragon; ++p) {
                int v = piece(c,p);
                int height = c == Attack ? rank(s) : 8 - rank(s);
                if (height >= (p == Knight ? 2 : (p == Pawn || p == Lance ? 1 : 0)))
                    valid[v] |= bit(s);
                step[v][s] = step[piece(c,group[p])][s];
                range[v][s] = step[v][s];
                if (p == Lance) range[v][s] |= forward[c][s];
                if (raw(p) == Bishop) range[v][s] |= diag[s];
                if (raw(p) == Rook) range[v][s] |= ortho[s];
                if (p<=King) origins[other(c)][s][p-1] = step[v][s];
            }
        }
    }
    assert(next == std::size(rays));
    // Invert a two-move geometric attack (move, then attack the king).
    // Occupancy and pins are deliberately ignored in this cheap prefilter.
    for (int k = 0; k < 81; ++k) {
        for (int from = 0; from < 81; ++from) {
            for (int p = Pawn; p <= Dragon; ++p) {
                if (p == King || p == Unused) continue;
                Bits to = range[piece(Defend,p)][k] & valid[p];
                if (promotable(p))
                    to |= range[piece(Defend,p+8)][k] & (rank(from) < 3 ? All : zone[Attack]);
                if (range[p][from] & to)
                    candidates[k][p >= Horse ? raw(p) : group[p]] |= bit(from);
            }
        }
    }
}
}  // namespace
void initialize() {
    static std::once_flag once;
    std::call_once(once, setup);
}
}  // namespace table

using namespace table;
namespace {
// A variable 128-bit shift takes several instructions on x86.
constexpr auto square_bits = [] {
    std::array<Bits,81> result{};
    for (int i=0; i<81; ++i) result[i] = bit(i);
    return result;
}();
inline Bits rook(int s, Bits occ) {
    return lines[s][0].attacks(occ) | lines[s][1].attacks(occ);
}
inline Bits bishop(int s, Bits occ) {
    return lines[s][2].attacks(occ) | lines[s][3].attacks(occ);
}
inline Bits sliders(const Board& b, int t, Side by) {
    auto m = b.pieces[by];
    return (m[Rook] & ortho[t]) | (m[Bishop] & diag[t]) | (m[Lance] & forward[other(by)][t]);
}
inline Bits short_attacks(const Board& b, int t, Side by) {
    auto m = b.pieces[by];
    auto v = origins[by][t];
    return (v[Pawn-1] & m[Pawn]) | (v[Knight-1] & m[Knight]) |
           (v[Silver-1] & m[Silver]) | (v[Gold-1] & m[Gold]) | (v[King-1] & m[King]);
}
// Compute the union once for all king moves and their mobility estimates.
// Group the short-range pieces by the directions in which they move. Horse
// and dragon are in the king group as well as their respective slider group.
inline Bits control(const Board& b, Bits occ) {
    const auto* m = b.pieces[Attack];
    Bits straight = m[Gold] | m[King];
    Bits forward_diag = straight | m[Silver], back_diag = m[Silver] | m[King];
    Bits sideways = straight | (forward_diag>>9) | ((back_diag<<9)&All) | (m[Knight]>>18);
    Bits c = ((forward_diag | m[Pawn])>>9) | (straight<<9) |
             ((sideways & ~files[8])<<1) | ((sideways & ~files[0])>>1);
    for (Bits v=m[Rook]; v;) c |= rook(pop(v),occ);
    for (Bits v=m[Bishop]; v;) c |= bishop(pop(v),occ);
    for (Bits v=m[Lance]; v;) {
        int s = pop(v);
        c |= lines[s][1].attacks(occ) & forward[Attack][s];
    }
    return c & All;
}
inline bool attacked(const Board& b, int t, Side by, Bits occ) {
    if (short_attacks(b,t,by)) return true;
    Bits v = sliders(b,t,by);
    while (v) if (!(between[t][pop(v)] & occ)) return true;
    return false;
}
// Like attacked(), after removing a man at its old square. Retain the
// early return on step attacks in the king mobility and mate tests.
inline bool held(const Board& b, int t, Bits occ, Bits exclude) {
    if (short_attacks(b,t,Attack) & ~exclude) return true;
    Bits v = sliders(b,t,Attack) & ~exclude;
    while (v) if (!(between[t][pop(v)] & occ)) return true;
    return false;
}
}  // namespace

Bits Board::attackers(int sq, Side by, Bits occ) const {
    Bits m = short_attacks(*this,sq,by);
    Bits v = sliders(*this,sq,by);
    while (v) {
        int from = pop(v);
        if (!(between[sq][from] & occ)) m |= square_bits[from];
    }
    return m;
}

bool Board::pawn_mate(Side s, int dst) const {
    // The new pawn attacks exactly the square the king vacates. A reply
    // must move that king or capture the pawn. No interposition is possible.
    const Side us = other(s);
    int k = king[us];
    Bits dest = step[King][k] & ~side[us];
    Bits occ = (occupied ^ square_bits[k]) | square_bits[dst];
    while (dest) if (!attacked(*this, pop(dest), s, occ)) return false;
    Bits sources = attackers(dst,us) & ~square_bits[k];
    while (sources) {
        int src = pop(sources);
        if (!attacked(*this,k,s,(occupied ^ square_bits[src]) | square_bits[dst])) return false;
    }
    return true;
}

void Board::checks(MoveList& list) const {
    const int k = king[Defend];
    const Bits ours = side[Attack], free = ~ours;
    Bits discoveries = 0;
    // Each occupied square lines up with the king along at most one ray.
    // For a discovered check the blocker must leave the *entire* segment.
    Bits blocked[81];
    Bits distant = sliders(*this,k,Attack);
    while (distant) {
        Bits path = between[k][pop(distant)];
        Bits blockers = path & occupied;
        if ((blockers & ours) && !many(blockers)) {
            discoveries |= blockers;
            blocked[first(blockers)] = path;
        }
    }

    Bits target[16];
    target[King] = 0;
    target[Pawn] = step[piece(Defend,Pawn)][k];
    target[Knight] = step[piece(Defend,Knight)][k];
    target[Silver] = step[piece(Defend,Silver)][k];
    target[Gold] = target[Tokin] = target[ProLance] = target[ProKnight] =
        target[ProSilver] = step[piece(Defend,Gold)][k];
    target[Lance] = lines[k][1].attacks(occupied) & forward[Defend][k];
    target[Bishop] = bishop(k,occupied);
    target[Rook] = rook(k,occupied);
    target[Horse] = target[Bishop] | step[King][k];
    target[Dragon] = target[Rook] | step[King][k];

    auto mask = candidates[k];
    auto men = pieces[Attack];
    Bits sources = discoveries | (mask[Pawn] & men[Pawn]) |
        (mask[Lance] & men[Lance]) | (mask[Knight] & men[Knight]) |
        (mask[Silver] & men[Silver]) | (mask[Gold] & men[Gold]) |
        (mask[Bishop] & men[Bishop]) | men[Rook];
    for (Bits u = sources; u;) {
        int s = pop(u), p = cell[s];
        Bits open = (discoveries & square_bits[s]) ? ~blocked[s] : 0;
        Bits normal = (target[p] | open) & valid[p];
        Bits prom = promotable(p) ?
            (target[p+8] | open) & (rank(s) < 3 ? All : zone[Attack]) : 0;
        Bits candidates = range[p][s] & free & (normal | prom);
        if (!candidates) continue;
        if (raw(p) == Rook) candidates &= rook(s,occupied) | step[p][s];
        else if (raw(p) == Bishop) candidates &= bishop(s,occupied) | step[p][s];
        else if (p == Lance) candidates &= lines[s][1].attacks(occupied);
        while (candidates) {
            int t = pop(candidates);
            if (prom & square_bits[t]) list.add(Move(s,t,p,at(t),true));
            if (normal & square_bits[t]) list.add(Move(s,t,p,at(t)));
        }
    }
    if (hand[Attack]) {
        for (int p = Rook; p >= Pawn; --p) {
            if (!(hand[Attack] & field(p))) continue;
            Bits dest = target[p] & ~occupied & valid[p];
            while (dest) {
                int t = pop(dest);
                if (p == Pawn && (!can_drop(Attack,p,t) || pawn_mate(Attack,t))) continue;
                list.add(Move::drop(p,t));
            }
        }
    }
    int own = king[Attack];
    if (own == None) return;
    // In a double-king problem also handle checks by the defender. The
    // destination may be a captured checker, no longer present after the move.
    Bits pin = 0, behind = sliders(*this,own,Defend);
    bool checked = short_attacks(*this,own,Defend) != 0;
    while (behind) {
        Bits blockers = between[own][pop(behind)] & occupied;
        if (!blockers) checked = true;
        else if (!many(blockers)) pin |= blockers;
    }
    int n = 0;
    for (Move m : list) {
        if (m.before == King) {
            if (attacked(*this,m.to(),Defend,occupied ^ square_bits[own])) continue;
        } else if (checked || (!m.is_drop() && (pin & square_bits[m.from()]))) {
            Bits occ = m.is_drop() ? occupied : occupied ^ square_bits[m.from()];
            if (attackers(own,Defend,occ | square_bits[m.to()]) & ~square_bits[m.to()]) continue;
        }
        list.moves[n++] = m;
    }
    list.size = n;
}

bool Board::can_block_by_drop(int to) const {
    Hand reserve = hand[Defend];
    for (int p=Rook; p>=Pawn; --p) {
        if (!(reserve & field(p)) || !can_drop(Defend,p,to)) continue;
        if (p==Pawn && to+9==king[Attack] && king[Attack]!=None && pawn_mate(Defend,to)) continue;
        return true;
    }
    return false;
}

template<bool Any>
bool Board::nonking_evasions(MoveList* list, Hand reserve, bool interpose, bool near_first) const {
    const int k = king[Defend];
    Bits ch = attackers(k,Attack);
    assert(ch);
    if (many(ch)) return false;
    int checker = first(ch);
    Bits block = interpose ? between[k][checker] : 0;
    auto board_moves = [&](int t) {
        Bits sources = attackers(t,Defend) & ~square_bits[k];
        while (sources) {
            int s = pop(sources), p = at(s);
            if (attackers(k,Attack,(occupied ^ square_bits[s]) | square_bits[t]) & ~square_bits[t]) continue;
            if constexpr (Any) return true;
            if (promotable(p) && (rank(s) >= 6 || rank(t) >= 6))
                list->add(Move(s,t,p,at(t),true));
            if (valid[piece(Defend,p)] & square_bits[t]) list->add(Move(s,t,p,at(t)));
        }
        return false;
    };
    auto drop_at = [&](int p, int t) {
        if (p == Pawn && (!can_drop(Defend,p,t) ||
            (king[Attack] != None && t+9 == king[Attack] && pawn_mate(Defend,t))))
            return false;
        if constexpr (Any) return true;
        list->add(Move::drop(p,t));
        return false;
    };
    if constexpr (!Any) {
        if (near_first && block) {
            board_moves(checker);
            const int step = (checker-k)/distance(k,checker);
            for (int t = k+step; t != checker; t += step) {
                board_moves(t);
                for (int p=Pawn; p<=Rook; ++p)
                    if ((reserve & field(p)) && (valid[piece(Defend,p)] & square_bits[t]))
                        drop_at(p,t);
            }
            return false;
        }
    }
    Bits dest = block | ch;
    while (dest) if (board_moves(pop(dest))) return true;
    if (block && reserve) {
        for (int p = Pawn; p <= Rook; ++p) {
            if (!(reserve & field(p))) continue;
            Bits drop = block & valid[piece(Defend,p)];
            while (drop) if (drop_at(p,pop(drop))) return true;
        }
    }
    return false;
}

bool Board::has_evasion(bool allow_drops, bool allow_interpositions) const {
    const int k = king[Defend];
    const Bits kingless = occupied ^ square_bits[k];
    Bits dest = step[King][k] & ~side[Defend];
    while (dest) if (!attacked(*this,pop(dest),Attack,kingless)) return true;
    return nonking_evasions<true>(nullptr,allow_drops ? hand[Defend] : 0,allow_interpositions);
}

Bits Board::evasions(MoveList& list, bool near_first) const {
    const int k = king[Defend];
    const Bits controlled = control(*this,occupied ^ square_bits[k]);
    Bits dest = step[King][k] & ~side[Defend] & ~controlled;
    while (dest) {
        int t = pop(dest);
        list.add(Move(k,t,King,at(t)));
    }
    nonking_evasions<false>(&list,hand[Defend],true,near_first);
    return controlled;
}

// A cheap estimate for move ordering only. Exclude the king's old
// square as well as its own men. On a capture the captured man no longer
// defends any of the neighbours.
int Board::flight_count(int t, Bits controlled) const {
    Bits dest = step[King][t] & ~side[Defend];
    int n = count(dest & ~controlled);
    if (!cell[t]) return n;
    // The king replaces the captured man, so occupancy at t is unchanged.
    // Recheck only neighbours which that man could have guarded.
    dest &= range[cell[t]][t] & controlled;
    Bits occ = occupied ^ square_bits[king[Defend]];
    while (dest) {
        int x = pop(dest);
        if (!held(*this,x,occ,square_bits[t])) ++n;
    }
    return n;
}

namespace {
struct MateFlights {
    const Board& b;
    int king;
    bool shared;
    Bits kingless, flights;
    MateFlights(const Board& b, bool share)
        : b(b), king(b.king[Defend]), shared(share), kingless(b.occupied ^ square_bits[king]),
          flights(share ? step[King][king] & ~b.side[Defend] & ~control(b,kingless) : 0) {}

    bool escapes(Move m) const {
        if (flights && Board::uncovered(flights,m)) return true;
        if (!(step[King][king] & square_bits[m.to()])) return false;
        // An unsupported drop next to the king leaves its destination
        // in the shared flight set. Moving a man may uncover a new guard.
        if (shared && m.is_drop()) return false;
        Bits from = m.is_drop() ? 0 : square_bits[m.from()];
        return !held(b,m.to(),kingless ^ from,from);
    }
};
}  // namespace

void Board::filter_mate_checks(MoveList& checks) const {
    if (checks.size<4) return;
    MateFlights test(*this,true);
    checks.size = int(std::remove_if(checks.begin(),checks.end(),
                                    [&](Move m) { return test.escapes(m); })-checks.begin());
}

Move Board::mate_one(const MoveList& list, Bits* out_flights) {
    const int k = king[Defend];
    MateFlights test(*this,list.size>=4);
    if (out_flights) *out_flights = test.flights;
    for (Move m : list) {
        if (m.is_drop() && m.before == Pawn) continue;
        if (test.escapes(m)) continue;
        if ((hand[Defend] & (field(Silver)|field(Gold)|field(Bishop)|field(Rook))) &&
            between[k][m.to()] && (m.is_drop() || !((ortho[k]|diag[k])&square_bits[m.from()]))) {
            // A single distant check can always be met by one of these
            // unrestricted drops. Retain possible discovered/double checks.
            continue;
        }
        play(Attack,m);
        bool mate = !has_evasion();
        undo(Attack,m);
        if (mate) return m;
    }
    return {};
}

namespace {
// The eight squares around the king lie at offsets
// -10,-9,-8,-1,+1,+8,+9,+10. Only these bits may be set in flights.
unsigned neighbour_mask(Bits flights, int k) {
    auto v = k<10 ? std::uint64_t(flights)<<(10-k) : std::uint64_t(flights>>(k-10));
    return unsigned((v&7) | ((v>>6)&8) | ((v>>7)&16) | ((v>>13)&224));
}

// A last check must cover every outstanding flight. Pretend that all
// attacking men are transparent to sliders, so even a ray uncovered by
// vacating the source square is included. Unless this already attacks
// the king, the moving man must itself give check. Ignore pins, promotion
// zones and blockers between the checking man and its targets.
struct LastCheck {
    struct Options {
        Bits minor{}, bishop{}, rook{};
        Hand distant{};
    } options[81][256];

    LastCheck() {
        for (int k=0; k<81; ++k) {
            // A pawn checking without promotion covers no other square.
            // Promotions of the minor pieces are included under Gold.
            for (int p : {Lance,Knight,Silver,Gold,Bishop,Rook,Horse,Dragon}) {
                for (Bits v=range[piece(Defend,p)][k]; v;) {
                    const int t = pop(v);
                    auto mask = neighbour_mask(range[p][t] & step[King][k],k);
                    for (unsigned subset=mask; subset; subset=(subset-1)&mask) {
                        auto& o = options[k][subset];
                        if (p<King && !(step[King][k] & square_bits[t]))
                            o.distant |= field(p);
                        if (raw(p)==Bishop) o.bishop |= square_bits[t];
                        else if (raw(p)==Rook) o.rook |= square_bits[t];
                        else o.minor |= square_bits[t];
                    }
                }
            }
        }
    }
};

bool cannot_cover(int k, Bits guard, Bits defenders, Hand hand, Bits rooks, Bits bishops,
                  Bits attackers) {
    if (guard & square_bits[k]) return false; // Possible discovered check.
    Bits flights = step[King][k] & ~defenders & ~guard;
    if (!flights) return false;
    static const LastCheck table;
    const auto& o = table.options[k][neighbour_mask(flights,k)];
    if (hand & o.distant) return false;
    Bits dest = o.minor;
    if (bishops || (hand & field(Bishop))) dest |= o.bishop;
    if (rooks || (hand & field(Rook))) dest |= o.rook;
    // A board move has to reach the checking square. A drop next to
    // the king needs support on that same square. Both imply a guard
    // even with pins and blockers ignored.
    return !(dest & ~attackers & guard);
}

// Guards of the current attackers if every ray is clear. In a sparse
// position this is cheaper than building the full set of occupied rays.
Bits transparent(const Board& b) {
    Bits guard = 0;
    for (Bits v=b.side[Attack]; v;) {
        int t = pop(v);
        guard |= range[b.cell[t]][t];
    }
    return guard;
}

// In a sparse position it is often cheaper to start from each man's
// full range and cut off just the rays with blockers. A short-range
// move never reaches past a blocker on the same ray.
Bits sparse_control(const Board& b, Bits occupied) {
    if (!occupied) return transparent(b);
    struct Rays {
        Bits beyond[81][81]{};
        Rays() {
            for (int from=0; from<81; ++from)
                for (Bits v=ortho[from]|diag[from]; v;) {
                    int to = pop(v);
                    for (Bits line=between[from][to]; line;)
                        beyond[from][pop(line)] |= square_bits[to];
                }
        }
    };
    static const Rays rays;
    Bits guards = 0;
    for (Bits v=b.side[Attack]; v;) {
        int from = pop(v);
        Bits moves = range[b.cell[from]][from];
        for (Bits block=moves&occupied; block;)
            moves &= ~rays.beyond[from][pop(block)];
        guards |= moves;
    }
    return guards;
}

// A five-ply refutation can use two ordinary king moves. Enumerate the
// possible shapes of the second check within two squares of the king.
// Sliding checks from the same direction far away have the same effect.
// Ignore blockers, pins, promotion zones and the support of the final
// checker. This gives the attacker *more* options on an infinite board.
struct CheckShapes {
    using Mask = std::uint64_t;
    Mask shape[16][81]{};
    Mask replies[16][8][256]{}; // major pieces, king step, uncovered neighbours
    static constexpr int Minor = 16;
    static constexpr int MajorB = 1, MajorR = 2, CanHorse = 4, CanDragon = 8;
    static int majors(const Board& b) {
        int r = 0;
        if ((b.hand[Attack]&field(Bishop)) || b.pieces[Defend][Bishop]) r |= MajorB;
        if ((b.hand[Attack]&field(Rook)) || b.pieces[Defend][Rook]) r |= MajorR;
        if (b.pieces[Attack][Bishop]) r |= MajorB|CanHorse;
        if (b.pieces[Attack][Rook]) r |= MajorR|CanDragon;
        return r;
    }
    Mask check(int k, Move m) const {
        int t = m.to();
        int i = 40 + 9*std::clamp(rank(t)-rank(k),-4,4) + std::clamp(file(t)-file(k),-4,4);
        return shape[m.after()][i];
    }
    static constexpr int on_board(int p) {
        return p==Bishop ? MajorB|CanHorse : p==Rook ? MajorR|CanDragon : 0;
    }

    // Direct checks from an existing man or a drop. Ignore blockers
    // and occupied destinations but respect the promotion zone.
    Mask move[81][16][81]{}, drop[81][8]{};
    void direct_checks() {
        for (int k=0; k<81; ++k) {
            for (int p : {Pawn,Lance,Knight,Silver,Gold,Bishop,Rook,Horse,Dragon}) {
                Bits checks = range[piece(Defend,p)][k];
                if (p<King) {
                    for (Bits v=checks&valid[p]; v;)
                        drop[k][p] |= check(k,Move::drop(p,pop(v)));
                }
                for (int f=0; f<81; ++f) {
                    auto& mask = move[k][p][f];
                    Bits reach = range[p][f];
                    for (Bits v=reach&checks&valid[p]; v;)
                        mask |= check(k,Move(f,pop(v),p,0));
                    if (promotable(p)) {
                        Bits dest = reach & range[piece(Defend,p+8)][k];
                        if (rank(f)>=3) dest &= zone[Attack];
                        while (dest) mask |= check(k,Move(f,pop(dest),p,0,true));
                    }
                }
            }
        }
    }
    Mask from(int k, int p, int f) const {
        return move[k][group[p]==Gold ? Gold : p][f];
    }
    Mask drops(int k, Hand h) const {
        Mask mask = 0;
        for (int p=Pawn; p<=Rook; ++p)
            if (h&field(p)) mask |= drop[k][p];
        return mask;
    }
    bool feasible(const Board& b, int k, Bits men, Hand hand, Mask shapes) const {
        if (!shapes) return false;
        if (shapes & drops(k,hand)) return true;
        for (Bits v=men & ~square_bits[k]; v;) {
            int f = pop(v);
            if (shapes & from(k,b.at(f),f)) return true;
        }
        return false;
    }

    CheckShapes() {
        constexpr int centre = 40;
        Bits region = 0;
        for (int y=2; y<=6; ++y)
            for (int x=2; x<=6; ++x) region |= bit(square(x,y));
        // The centre is far enough from all four edges to represent
        // every reach into the five-by-five region, including a horse
        // or dragon one square outside it.
        struct Shape { Bits guard; int contact; };
        Shape shapes[64];
        int size = 0;
        int finish[256]{};
        for (int p : {Pawn,Lance,Knight,Silver,Gold,Bishop,Rook,Horse,Dragon}) {
            int available = p==Bishop ? MajorB : p==Rook ? MajorR :
                            p==Horse ? CanHorse : p==Dragon ? CanDragon : Minor;
            for (Bits v=range[piece(Defend,p)][centre]; v;) {
                int t = pop(v);
                Bits guard = region & range[p][t];
                unsigned cover = neighbour_mask(guard & step[King][centre],centre);
                for (unsigned f=cover;; f=(f-1)&cover) {
                    finish[f] |= available;
                    if (!f) break;
                }
                int contact = (step[King][centre] & bit(t)) ? t : None;
                int i = 0;
                while (i<size && (shapes[i].guard!=guard || shapes[i].contact!=contact)) ++i;
                if (i==size) {
                    if (size==64) throw std::logic_error("unexpected check shape");
                    shapes[size++] = {guard,contact};
                }
                shape[p][t] = Mask(1)<<i;
            }
        }
        for (int p=Tokin; p<=ProSilver; ++p) {
            std::copy_n(shape[Gold],81,shape[p]);
        }
        direct_checks();
        Bits flights = step[King][centre];
        for (int dir=0; dir<8; ++dir) {
            int q = pop(flights);
            for (int i=0; i<size; ++i) {
                auto [guard,contact] = shapes[i];
                unsigned cover = neighbour_mask(guard & step[King][q],q);
                for (unsigned f=0; f<256; ++f) {
                    // The check can cover the flight itself. If the king
                    // takes the checker, or that man moves again, none of
                    // its old guards is required to remain available.
                    int need = finish[q==contact ? f : f & ~cover];
                    for (int r=0; r<16; ++r)
                        if ((guard & bit(q)) || (finish[f] & (r|Minor|(r<<2))) || (need & (r|Minor)))
                            replies[r][dir][f] |= Mask(1)<<i;
                }
            }
        }
    }
    // Only direct checks are possible when no transparent ray attacks k.
    // Each safe step of the king has to be covered now or on the last move.
    Mask possible(int k, Bits open, int majors, Mask candidates) const {
        Bits flights = step[King][k] & open;
        unsigned mask = neighbour_mask(flights,k);
        while (mask) {
            int q = pop(flights), dir = std::countr_zero(mask);
            mask &= mask-1;
            candidates &= replies[majors][dir][neighbour_mask(open & step[King][q],q)];
            if (!candidates) break;
        }
        return candidates;
    }
    static const CheckShapes& get() {
        static const CheckShapes table;
        return table;
    }
};

// If a king flight lies outside the full range of every attacker,
// the next check must be direct. Try to rule out every such check
// using the remaining board men and the actual hand after the move.
struct FiveFlights {
    const Board& b;
    const CheckShapes& t = CheckShapes::get();
    int majors;
    Bits open;
    explicit FiveFlights(const Board& b) : b(b), majors(t.majors(b)) {
        open = All & ~transparent(b) & ~(b.side[Defend]^square_bits[b.king[Defend]]);
    }
    bool refutes(Move m) const {
        int k = b.king[Defend], to = m.to(), p = m.after();
        Bits here = square_bits[to];
        Bits men = b.side[Attack], before = open;
        if (!m.is_drop()) {
            men ^= square_bits[m.from()];
            before = All & ~(b.side[Defend]^square_bits[k]);
            if (m.capture) before |= here;
            for (Bits v=men; v;) {
                int f = pop(v);
                before &= ~range[b.cell[f]][f];
            }
        }
        Bits flights = before & step[King][k];
        if (!flights) return false;
        Hand hand = b.hand_after(Attack,m);
        constexpr auto all = ~CheckShapes::Mask(0);
        if (flights & here) {
            auto shapes = t.possible(to,before,majors,all);
            if (!t.feasible(b,to,men,hand,shapes)) return true;
        }
        Bits after = before & ~range[p][to];
        int r = majors | t.on_board(raw(p));
        for (Bits v=flights&after&~here; v;) {
            int q = pop(v);
            auto shapes = t.possible(q,after,r,all);
            if (!(shapes & t.from(q,p,to)) && !t.feasible(b,q,men,hand,shapes)) return true;
        }
        return false;
    }
};

// Share the optimistic attack map across all non-capturing checks.
// For each legal king flight, include the new man at full range unless
// the king is taking it. Leaving guards by captured men in the map only
// makes the test more conservative.
struct FlightTest {
    Bits defenders, guard, flights;
    explicit FlightTest(const Board& b, bool sparse = false) {
        int k = b.king[Defend];
        defenders = b.side[Defend] ^ square_bits[k];
        guard = sparse ? sparse_control(b,defenders) : control(b,defenders);
        flights = step[King][k] & ~defenders & ~guard;
    }
    bool refutes(const Board& b, Move m) const {
        if (!flights || m.capture) return false;
        const int t = m.to(), p = m.after();
        Hand h = b.hand_after(Attack,m);
        Bits own = b.side[Attack];
        if (!m.is_drop()) own ^= square_bits[m.from()];
        Bits r = b.pieces[Attack][Rook], a = b.pieces[Attack][Bishop];
        if ((flights & square_bits[t]) && cannot_cover(t,guard,defenders,h,r,a,own))
            return true;
        if (raw(p)==Rook) r |= square_bits[t];
        if (raw(p)==Bishop) a |= square_bits[t];
        Bits after = guard | range[p][t];
        for (Bits v=flights & ~after & ~square_bits[t]; v;)
            if (cannot_cover(pop(v),after,defenders,h,r,a,own | square_bits[t])) return true;
        return false;
    }
};

// A king move, or the legal capture of a single checker, can never be
// a futile interposition. Look for such a reply whose successor has no
// qualifying last check. A ray with *only* interpositions needs the
// ordinary search with all the tsume rules, so leave it undecided here.
bool no_last_check(Board& b, bool surplus) {
    const int k = b.king[Defend];
    Bits defenders = b.side[Defend] ^ square_bits[k];
    if (cannot_cover(k,control(b,defenders),defenders,b.hand[Attack],
                     b.pieces[Attack][Rook],b.pieces[Attack][Bishop],b.side[Attack])) return true;
    MoveList checks;
    b.generate(Attack,checks);
    MateFlights test(b,true);
    for (Move x : checks) {
        if ((x.is_drop() && x.before==Pawn) || test.escapes(x)) continue;
        if (surplus && !b.hand_after(Attack,x)) continue;
        b.play(Attack,x);
        bool escapes = b.has_evasion(false,false);
        b.undo(Attack,x);
        if (!escapes) return false;
    }
    return true;
}


// For a direct last check the moved man must cover every outstanding
// flight. Precompute possible landing squares, indexed by that set of
// flights. A promoted minor uses the gold mask.
struct FinalChecks {
    struct Destinations {
        Bits to[9]{};
        static int index(int p) { return (p>=Horse ? p-6 : group[p])-1; }
        Bits& operator[](int p) { return to[index(p)]; }
        Bits operator[](int p) const { return to[index(p)]; }
    } options[81][256];

    FinalChecks() {
        for (int k=0; k<81; ++k)
            for (int p : {Pawn,Lance,Knight,Silver,Gold,Bishop,Rook,Horse,Dragon})
                for (Bits v=range[piece(Defend,p)][k]; v;) {
                    int t = pop(v);
                    auto cover = neighbour_mask(range[p][t]&step[King][k],k);
                    for (auto f=cover;; f=(f-1)&cover) {
                        options[k][f][p] |= square_bits[t];
                        if (!f) break;
                    }
                }
    }
};

// A direct check can be restricted to destinations covering all
// outstanding flights. With two kings, a pinned move or a failure
// to answer a countercheck must not count as a mate.
bool no_direct_mate(Board& b, bool surplus) {
    int k = b.king[Defend];
    Bits defenders = b.side[Defend] ^ square_bits[k];
    Bits guard = sparse_control(b,defenders);
    if (guard & square_bits[k]) return no_last_check(b,surplus); // possible discovery
    static const FinalChecks table;
    auto& dst = table.options[k][neighbour_mask(step[King][k]&~defenders&~guard,k)];
    Hand h = b.hand[Attack];
    auto mates = [&](Move m) {
        b.play(Attack,m);
        bool holds = !b.has_evasion(false,false) && !b.checkers(Attack);
        b.undo(Attack,m);
        return holds;
    };
    // A mating pawn drop is illegal. Other contact drops need support.
    Bits empty = ~b.occupied & (~step[King][k] | guard);
    for (int p=Rook; p>=Lance; --p) {
        if (!(h&field(p)) || (surplus && h==unit(p))) continue;
        for (Bits v=dst[p]&empty&valid[p]; v;) {
            int t = pop(v);
            if (!(between[k][t]&b.occupied) && mates(Move::drop(p,t))) return false;
        }
    }
    Bits free = surplus && !h ? b.side[Defend] : ~b.side[Attack];
    for (Bits v=b.side[Attack]; v;) {
        int from = pop(v), p = b.at(from);
        // A king can only give a discovered check. Those positions
        // went to the general test above.
        if (p==King) continue;
        Bits normal = dst[p]&valid[p];
        Bits prom = promotable(p) ? dst[p+8] & (rank(from)<3 ? All : zone[Attack]) : 0;
        for (Bits targets=range[p][from]&free&(normal|prom); targets;) {
            int t = pop(targets);
            if ((between[from][t]&b.occupied) ||
                (between[t][k]&(b.occupied^square_bits[from]))) continue;
            if ((prom&square_bits[t]) && mates(Move(from,t,p,b.at(t),true))) return false;
            if ((normal&square_bits[t]) && mates(Move(from,t,p,b.at(t)))) return false;
        }
    }
    return true;
}

// Prefer a capture, then the flight with the most unguarded neighbours.
// The estimate orders candidates. Every retained move is checked on the
// actual board, with the captured man removed.
Move pick_flight(const Board& b, Bits& flights, Bits controlled) {
    int t;
    if (Bits takes = flights & b.side[Attack]) t = first(takes);
    else {
        t = first(flights);
        int best = -1;
        for (Bits v=flights; v;) {
            int q = pop(v);
            int room = count(step[King][q] & ~b.side[Defend] & ~controlled);
            if (room>best) { best = room; t = q; }
        }
    }
    flights ^= bit(t);
    return Move(b.king[Defend],t,King,b.at(t));
}

// Try two king moves and the board captures of the checker. All moves
// here spend a ply and have no discount for a subsequent capture.
template<bool Sparse = false, class Test>
Move resisting_reply(Board& b, Test resists) {
    const int k = b.king[Defend];
    Bits occ = b.occupied ^ square_bits[k];
    Bits controlled = Sparse ? sparse_control(b,occ) : control(b,occ);
    Bits flights = step[King][k] & ~b.side[Defend] & ~controlled;
    auto test = [&](Move d) {
        b.play(Defend,d);
        bool safe = resists();
        b.undo(Defend,d);
        return safe;
    };
    for (int i=0; i<2 && flights; ++i) {
        Move d = pick_flight(b,flights,controlled);
        if (test(d)) return d;
    }
    Bits check = b.checkers(Defend);
    if (!check || many(check)) return {};
    const int t = first(check);
    for (Bits v=b.attackers(t,Defend) & ~bit(k); v;) {
        int q = pop(v), p = b.at(q);
        if (b.attackers(k,Attack,b.occupied ^ bit(q)) & ~bit(t)) continue;
        bool promote = promotable(p) && (rank(q)>=6 || rank(t)>=6);
        Move d(q,t,p,b.at(t),promote);
        if (test(d)) return d;
    }
    return {};
}

template<bool Sparse = false>
bool refuted_check(Board& b, Move x, bool surplus) {
    b.play(Attack,x);
    bool safe = bool(resisting_reply<Sparse>(b,[&] {
        return Sparse || count(b.side[Attack])<=8 ? no_direct_mate(b,surplus)
                                                  : no_last_check(b,surplus);
    }));
    b.undo(Attack,x);
    return safe;
}
}  // namespace

void Board::filter_three_checks(MoveList& checks, bool surplus) {
    FlightTest fast(*this);
    checks.size = int(std::remove_if(checks.begin(),checks.end(),
        [&](Move m) { return fast.refutes(*this,m) || refuted_check(*this,m,surplus); })
        - checks.begin());
}

void Board::filter_five_checks(MoveList& checks) const {
    FiveFlights test(*this);
    checks.size = int(std::remove_if(checks.begin(),checks.end(),
        [&](Move m) { return test.refutes(m); }) - checks.begin());
}

Move Board::four_ply_reply(bool surplus, bool sparse) {
    if (sparse || count(side[Attack])<=8) return resisting_reply<true>(*this,[&] {
        FlightTest fast(*this,true);
        const int k = king[Defend];
        const auto& shapes = CheckShapes::get();
        Bits guards = fast.defenders ? transparent(*this) : fast.guard;
        constexpr auto all = ~CheckShapes::Mask(0);
        auto possible = all;
        // If a pre-existing ray reaches the king, the next check may
        // be discovered. Never require a direct checking shape then.
        if (!(guards & square_bits[k])) {
            possible = shapes.possible(k,All & ~guards & ~fast.defenders,shapes.majors(*this),all);
            if (!shapes.feasible(*this,k,side[Attack],hand[Attack],possible)) return true;
        }
        MoveList checks;
        generate(Attack,checks);
        for (Move m : checks) {
            if (possible!=all && !(possible & shapes.check(k,m))) continue;
            if (!fast.refutes(*this,m) && !refuted_check<true>(*this,m,surplus)) return false;
        }
        return true;
    });
    return resisting_reply(*this,[&] {
        MoveList checks;
        generate(Attack,checks);
        FlightTest fast(*this);
        return std::all_of(checks.begin(),checks.end(),[&](Move x) {
            return fast.refutes(*this,x) || refuted_check(*this,x,surplus);
        });
    });
}

Move Board::four_ply_flight(bool surplus) {
    Move d = four_ply_reply(surplus);
    return d.before==King ? d : Move{};
}

namespace {
constexpr std::string_view letters = ".PLNSGBRK";
int read_piece(char c) {
    auto i = letters.find(char(std::toupper(static_cast<unsigned char>(c))));
    if (i == std::string_view::npos || !i) throw std::invalid_argument("SFEN に不明な駒があります。");
    return int(i);
}
}  // namespace

char piece_name(int p) { return letters[p == King ? King : raw(p)]; }
std::string square_name(int sq) { return {char('1'+file(sq)), char('a'+rank(sq))}; }
std::string Move::usi() const {
    if (!code) return "none";
    std::string s = is_drop() ? std::string{piece_name(before),'*'}
                              : square_name(from());
    s += square_name(to());
    if (promotes()) s += '+';
    return s;
}

Board Board::parse(std::string_view text) {
    initialize();
    Board b;
    std::istringstream in{std::string(text)};
    std::string rows, turn, hands, moves, extra;
    if (!(in >> rows >> turn >> hands) || (turn != "b" && turn != "w"))
        throw std::invalid_argument("SFEN の盤面、手番、持駒、手数を確認してください。");
    if (in >> moves) {
        int ply;
        auto [ptr,ec] = std::from_chars(moves.data(),moves.data()+moves.size(),ply);
        if (ec != std::errc{} || ptr != moves.data()+moves.size() || ply <= 0 || in >> extra)
            throw std::invalid_argument("SFEN の手数が正しくありません。");
    }
    int x = 8, y = 0;
    bool promote = false;
    int seen[9]{};
    auto color = [](char c) { return Side(bool(std::islower(static_cast<unsigned char>(c)))); };
    for (char c : rows) {
        if (c == '/') {
            if (promote || x != -1 || y == 8) throw std::invalid_argument("SFEN の段の長さが正しくありません。");
            x = 8;
            ++y;
        } else if (c == '+') {
            if (promote) throw std::invalid_argument("SFEN の成り記号が重複しています。");
            promote = true;
        } else if ('1' <= c && c <= '9') {
            if (promote) throw std::invalid_argument("空き升には成り記号を指定できません。");
            x -= c-'0';
        } else {
            int p = read_piece(c);
            Side s = color(c);
            if (x < 0 || (promote && !promotable(p))) throw std::invalid_argument("SFEN の駒の指定が正しくありません。");
            if (p == King) {
                if (b.king[s] != None) throw std::invalid_argument("一方の玉が複数あります。");
            } else if (++seen[p] > stock[p]) throw std::invalid_argument("同種の駒が多すぎます。");
            int sq = square(x--,y);
            b.put(s,p+(promote ? 8 : 0),sq);
            promote = false;
        }
    }
    if (x != -1 || y != 8 || promote) throw std::invalid_argument("盤面を９×９で指定してください。");
    if (hands != "-") {
        int n = 0;
        for (char c : hands) {
            if (c >= '0' && c <= '9') {
                n = 10*n+c-'0';
                if (n <= 0 || n > 18) throw std::invalid_argument("持駒の枚数が正しくありません。");
            } else {
                int p = read_piece(c);
                n = std::max(1,n);
                if (p == King || (seen[p] += n) > stock[p]) throw std::invalid_argument("持駒の種類または枚数が正しくありません。");
                b.hand[color(c)] += n * unit(p);
                n = 0;
            }
        }
        if (n) throw std::invalid_argument("持駒の枚数に対応する駒がありません。");
    }
    if (b.king[Defend] == None) throw std::invalid_argument("後手玉がありません。");
    return b;
}

void Board::validate(Side turn, bool require_check) const {
    if (checkers(other(turn))) throw std::invalid_argument("手番側がすでに相手の玉に王手をかけています。");
    if (require_check && turn == Defend && !checkers(Defend)) throw std::invalid_argument("後手玉に王手がかかっていません。");
    for (Side s : {Attack, Defend}) {
        for (Bits m : files)
            if (many(pieces[s][Pawn] & m)) throw std::invalid_argument("二歩があります。");
        for (Bits m = side[s]; m;) {
            int t = pop(m);
            if (!(bit(t) & valid[cell[t]])) throw std::invalid_argument("行き所のない駒があります。");
        }
    }
}

// USI "moves" may contain quiet game moves before the checking sequence.
// Match the physical move rules here. Search uses checks() and evasions().
Move Board::parse_move(Side turn, std::string_view name) const {
    auto invalid = [&]() -> Move {
        throw std::invalid_argument("指し手 " + std::string(name) + " は合法手ではありません。");
    };
    auto sq = [](char f, char r) {
        return f>='1' && f<='9' && r>='a' && r<='i' ? square(f-'1',r-'a') : None;
    };
    if (name.size()!=4 && (name.size()!=5 || name[4]!='+')) return invalid();
    const int t = sq(name[2],name[3]);
    if (t==None) return invalid();
    Move m{};
    if (name[1]=='*') {
        auto p = letters.find(name[0]);
        if (p==0 || p>Rook || name.size()!=4 || at(t) ||
            !number(hand[turn],int(p)) || !can_drop(turn,int(p),t)) return invalid();
        auto enemy = king[other(turn)];
        if (p==Pawn && enemy!=None && (step[piece(turn,Pawn)][t]&bit(enemy)) &&
            pawn_mate(turn,t)) return invalid();
        m = Move::drop(int(p),t);
    } else {
        int s = sq(name[0],name[1]);
        if (s==None || !(side[turn]&bit(s)) || side[turn]&bit(t) || at(t)==King ||
            !(range[cell[s]][s]&bit(t)) || between[s][t]&occupied) return invalid();
        bool promote = name.size()==5;
        if (promote ? !promotable(at(s)) || !(zone[turn]&(bit(s)|bit(t)))
                    : !(valid[cell[s]]&bit(t))) return invalid();
        m = Move(s,t,at(s),at(t),promote);
    }
    Board b = *this;
    b.play(turn,m);
    if (b.checkers(turn)) return invalid();
    return m;
}
}  // namespace tsume
