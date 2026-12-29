#pragma once

#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>

namespace tsume {

// Sente always attacks. Gote always defends, including at a white root.
enum Side : int { Attack = 0, Defend = 1 };
constexpr Side other(Side side) { return Side(1 - side); }
enum Kind : int {
    Empty, Pawn, Lance, Knight, Silver, Gold, Bishop, Rook, King,
    Tokin, ProLance, ProKnight, ProSilver, Unused, Horse, Dragon
};
constexpr int kind(int piece) { return piece & 15; }
constexpr int raw(int piece) { return piece & 7; }
constexpr int piece(Side s, int p) { return (int(s) << 4) | p; }
constexpr bool promotable(int p) { return p > 0 && p < King && p != Gold; }
constexpr int stock[] = {0, 18, 4, 4, 4, 4, 2, 2, 1};
constexpr int file(int sq) { return sq % 9; }
constexpr int rank(int sq) { return sq / 9; }
constexpr int square(int x, int y) { return 9 * y + x; }
constexpr int distance(int a, int b) {
    return std::max(std::abs(file(a) - file(b)), std::abs(rank(a) - rank(b)));
}
constexpr int mirror_file(int sq) { return square(8-file(sq),rank(sq)); }
constexpr int None = 81;
constexpr int MaxMoves = 640;
using Key = std::uint64_t;
using Bits = __uint128_t;
constexpr Bits bit(int sq) { return Bits(1) << sq; }
constexpr Bits All = bit(81) - 1;
inline int first(Bits b) {
    assert(b);
    return std::uint64_t(b) ? std::countr_zero(std::uint64_t(b))
                            : 64 + std::countr_zero(std::uint64_t(b >> 64));
}
inline int pop(Bits& b) {
    int s = first(b);
    b &= b - 1;
    return s;
}
inline int count(Bits b) {
    return std::popcount(std::uint64_t(b)) + std::popcount(std::uint64_t(b >> 64));
}
constexpr bool many(Bits b) { return b & (b - 1); }

// One zero separator per field permits simultaneous component-wise comparison.
using Hand = std::uint32_t;
constexpr int shift[] = {0, 0, 6, 10, 14, 18, 22, 25};
constexpr Hand unit(int p) { return Hand(1) << shift[p]; }
constexpr Hand field(int p) { return (p == Pawn ? 31u : p >= Bishop ? 3u : 7u) << shift[p]; }
constexpr int number(Hand h, int p) { return int((h & field(p)) >> shift[p]); }
constexpr Hand Guard = (1u<<5)|(1u<<9)|(1u<<13)|(1u<<17)|(1u<<21)|(1u<<24)|(1u<<27);
constexpr bool covers(Hand a, Hand b) { return ((a - b) & Guard) == 0; }
constexpr Hand hand_max(Hand a, Hand b) {
    Hand borrow = (a - b) & Guard;
    // Extend each borrow bit to the lower bits of its own field.
    constexpr Hand large = 1u<<5, small = (1u<<24)|(1u<<27);
    constexpr Hand medium = Guard ^ large ^ small;
    Hand mask = borrow - (((borrow & large) >> 5) |
                          ((borrow & medium) >> 3) |
                          ((borrow & small) >> 2));
    return a ^ ((a ^ b) & mask);
}
constexpr Hand hand_min(Hand a, Hand b) { return a ^ b ^ hand_max(a, b); }

struct Move {
    // Low 15 bits suffice for TT storage. The two piece types are cached
    // for fast board updates. A drop encodes its type in the source.
    std::uint16_t code;
    std::uint8_t before, capture;
    constexpr Move() = default;
    constexpr Move(int from, int to, int p, int cap, bool promote = false)
        : code(std::uint16_t(to | from << 7 | int(promote) << 14)),
          before(std::uint8_t(p)), capture(std::uint8_t(cap)) {}
    static constexpr Move drop(int p, int to) { return Move(80 + p, to, p, 0); }
    constexpr int from() const { return (code >> 7) & 127; }
    constexpr int to() const { return code & 127; }
    constexpr bool is_drop() const { return from() >= None; }
    // For a legal evasion, the only non-capturing board moves other
    // than king moves are interpositions on a checking ray.
    constexpr bool interposes() const { return !is_drop() && before!=King && !capture; }
    constexpr bool promotes() const { return code & (1 << 14); }
    constexpr int after() const { return before + (promotes() ? 8 : 0); }
    constexpr explicit operator bool() const { return code != 0; }
    constexpr bool operator==(Move b) const { return code == b.code; }
    constexpr Move mirrored() const {
        if (!code) return {};
        return Move(is_drop() ? from() : mirror_file(from()),mirror_file(to()),before,capture,promotes());
    }
    // Preserve the representative after a symmetric prefix.
    constexpr bool second_wing() const { return code>mirrored().code; }
    std::string usi() const;
};
static_assert(sizeof(Move) == 4);

struct MoveList {
    Move moves[MaxMoves];
    int size = 0;
    void add(Move m) {
        if (size >= MaxMoves) [[unlikely]] throw std::overflow_error("move capacity");
        moves[size++] = m;
    }
    Move* begin() { return moves; }
    Move* end() { return moves + size; }
    const Move* begin() const { return moves; }
    const Move* end() const { return moves + size; }
    // Include moves onto the middle file from opposite sides.
    void fold_mirrors() {
        size = int(std::remove_if(begin(),end(),
            [](Move m) { return m.second_wing(); }) - begin());
    }
    Move find(std::uint16_t code) const {
        for (Move m : *this) if (m.code == code) return m;
        return {};
    }
};

namespace table {
extern Bits step[32][81], range[32][81], between[81][81];
extern Bits ortho[81], diag[81], forward[2][81], files[9], zone[2], valid[32];
extern Key zobrist[32][81];
extern std::uint8_t group[16];
void initialize();
}  // namespace table

struct Board {
    std::uint8_t cell[81]{};
    int king[2] = {None, None};
    Hand hand[2]{};
    // Path length from the GUI position, independent of local search stacks.
    // Copied with the board, never part of the position key or repetition test.
    int search_ply = 0;
    Key key = 0; // board only. Within a search the board fixes the total in hand.
    Bits occupied = 0, side[2]{}, pieces[2][9]{};
    int at(int sq) const { return kind(cell[sq]); }

    static Board parse(std::string_view sfen);
    bool symmetric() const {
        if (file(king[Defend])!=4) return false;
        Bits pairs = occupied & ~table::files[4];
        while (pairs) {
            int t = pop(pairs), u = mirror_file(t);
            if (cell[t]!=cell[u]) return false;
            pairs ^= bit(u);
        }
        return true;
    }
    Board mirrored() const {
        Board b;
        b.search_ply = search_ply;
        for (Side s : {Attack, Defend}) {
            b.hand[s] = hand[s];
            for (Bits pieces_left = side[s]; pieces_left;) {
                int i = pop(pieces_left);
                b.put(s,at(i),mirror_file(i));
            }
        }
        return b;
    }
    void validate(Side turn, bool require_check = true) const;
    void checks(MoveList& list) const;
    // Returns all squares attacked with the defending king removed.
    // The proof search wants captures before blocks, then every way of
    // blocking a square together, starting next to the king.
    Bits evasions(MoveList& list, bool near_first = false) const;
    // With drops disabled this still includes captures and board interpositions.
    bool has_evasion(bool allow_drops = true, bool allow_interpositions = true) const;
    // Precondition: m is a legal evasion. Test the square against all
    // legal drops, even ones that may subsequently be judged futile.
    bool lone_interposition(Move m) const {
        return m.interposes() && !can_block_by_drop(m.to());
    }
    // Return the pre-move king flights through 'flights' when the list
    // is large enough for the shared attack map. Otherwise set it to 0.
    Move mate_one(const MoveList& list, Bits* flights = nullptr);
    // Remove checks refuted by a king step, including taking the checker.
    // Keep checks which might have only futile interpositions as replies.
    void filter_mate_checks(MoveList& checks) const;
    // Remove only checks refuted within a three-ply window. If surplus
    // is set, a mate in exactly three must leave material in hand.
    void filter_three_checks(MoveList& checks, bool surplus);
    // A check and two king flights under an optimistic attack map.
    void filter_five_checks(MoveList& checks) const;
    // A legal king move or capture after which every check passes that same
    // refutation test. No move means that a full search is needed.
    Move four_ply_reply(bool surplus, bool sparse = false);
    // Compatibility for callers which can use only a king flight.
    Move four_ply_flight(bool surplus);
    // An old flight outside the moving man's reach can only be covered
    // by a ray through its vacated source. Ignore blockers on both rays.
    static Bits uncovered(Bits flights, Move m) {
        Bits left = flights & ~table::range[m.after()][m.to()];
        if (left && !m.is_drop()) left &= ~(table::ortho[m.from()] | table::diag[m.from()]);
        return left;
    }
    int flight_count(int destination, Bits controlled) const;
    void generate(Side turn, MoveList& list) const {
        list.size = 0;
        if (turn == Attack) checks(list);
        else evasions(list);
    }
    Move parse_move(Side turn, std::string_view usi) const;
    Bits attackers(int sq, Side by, Bits occ) const;
    Bits attackers(int sq, Side by) const { return attackers(sq, by, occupied); }
    Bits checkers(Side s) const {
        return king[s] == None ? Bits(0) : attackers(king[s], other(s));
    }
    bool can_drop(Side s, int p, int sq) const {
        return (table::valid[piece(s,p)] & bit(sq)) &&
               (p != Pawn || !(pieces[s][Pawn] & table::files[file(sq)]));
    }

    Key key_after(Side s, Move m) const {
        auto& z = table::zobrist;
        Key k = key ^ z[piece(s,m.after())][m.to()];
        if (!m.is_drop()) k ^= z[piece(s,m.before)][m.from()];
        if (m.capture) k ^= z[piece(other(s),m.capture)][m.to()];
        return k;
    }
    Hand hand_after(Side s, Move m) const {
        Hand h = hand[s];
        if (m.is_drop()) return h - unit(m.before);
        return m.capture ? h + unit(raw(m.capture)) : h;
    }
    void play(Side s, Move m) {
        assert(m && at(m.to()) == m.capture && m.capture != King);
        ++search_ply;
        if (m.is_drop()) {
            assert(number(hand[s], m.before));
            hand[s] -= unit(m.before);
        } else {
            assert(cell[m.from()] == piece(s, m.before));
            toggle(s, m.before, m.from());
            cell[m.from()] = 0;
        }
        if (m.capture) {
            toggle(other(s), m.capture, m.to());
            hand[s] += unit(raw(m.capture));
        }
        put(s, m.after(), m.to());
    }
    void undo(Side s, Move m) {
        --search_ply;
        toggle(s, m.after(), m.to());
        cell[m.to()] = 0;
        if (m.capture) {
            hand[s] -= unit(raw(m.capture));
            put(other(s), m.capture, m.to());
        }
        if (m.is_drop()) hand[s] += unit(m.before);
        else put(s, m.before, m.from());
    }
    // Virtual immediate capture after an interposition. Restore the defender's
    // pawn/piece instead of adding a new resource to the attacker.
    void give_back(int p) {
        hand[Attack] -= unit(p);
        hand[Defend] += unit(p);
    }
    void reclaim(int p) {
        hand[Defend] -= unit(p);
        hand[Attack] += unit(p);
    }

private:
    void toggle(Side s, int p, int sq) {
        Bits b = bit(sq);
        occupied ^= b;
        side[s] ^= b;
        pieces[s][table::group[p]] ^= b;
        if (p >= Horse) pieces[s][raw(p)] ^= b;
        key ^= table::zobrist[piece(s,p)][sq];
    }
    void put(Side s, int p, int sq) {
        toggle(s, p, sq);
        cell[sq] = std::uint8_t(piece(s,p));
        if (p == King) king[s] = sq;
    }
    bool pawn_mate(Side s, int dst) const;
    bool can_block_by_drop(int to) const;
    template<bool Any> bool nonking_evasions(MoveList* list, Hand reserve, bool interpose = true,
                                             bool near_first = false) const;
};

std::string square_name(int sq);
char piece_name(int p);
}  // namespace tsume
