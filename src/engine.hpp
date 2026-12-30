#pragma once

#include "transposition.hpp"
#include <array>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <type_traits>
#include <utility>

namespace tsume {
namespace search {
using Clock = std::chrono::steady_clock;
// Private to the search testing a return to an attacking position.
// Normal move codes occupy only the low 15 bits.
constexpr std::uint16_t VirtualCapture = 1u<<15;

// At long horizons, disproving one candidate check independently of
// length can replace many searches at successively smaller windows.
constexpr int LongEscape = 128'000'000;
constexpr int WideEscape = 180'000'000;
constexpr int nonpawn_count(Hand h) {
    return number(h,Rook) + number(h,Bishop) + number(h,Gold) + number(h,Silver) +
           number(h,Knight) + number(h,Lance);
}
constexpr int escape_effort(int plies, Hand h) {
    if (plies>=18 && nonpawn_count(h)>=5) return WideEscape;
    return plies>=32 ? LongEscape : 8'000'000;
}

struct StateKey {
    Key key;
    Hand hand;
};

// A separate chain is required because a nested scout may use Path.
// In the auxiliary game, free captures strictly shorten a ray or remove
// a piece. A return to the same diagram still costs positive plies.
struct WindowPath {
    struct Step {
        Step*& head;
        Step* previous;
        Key key;
        Hand hand;
        int ply;
        Step(WindowPath& p, Key k, Hand h, int depth)
            : head(p.top[k&4095]), previous(head), key(k), hand(h), ply(depth) {
            head = this;
        }
        ~Step() { head = previous; }
        int repeat(int base, bool dominance) const {
            for (auto* q=previous; q && q->ply>=base; q=q->previous)
                if (q->key==key && (dominance ? covers(q->hand,hand) : q->hand==hand))
                    return q->ply;
            return -1;
        }
    };
    Step* top[4096]{};
};

// Minimum hand required before playing m to have at least h after it.
// The same operation applies to attack proofs and to defence lines.
inline Hand required_before(Hand h, Move m) {
    if (m.is_drop()) return h + unit(m.before);
    if (m.capture && (h & field(raw(m.capture)))) return h - unit(raw(m.capture));
    return h;
}

// A strategy transferred to a stronger attacking hand can contain
// branches which no legal defending hand could play in their entirety.
// Bound the demand from such a branch before it can carry out of the
// packed field. The cap still distinguishes every feasible hand.
inline Hand demand_before(Hand h, Move m) {
    if (m.is_drop() && number(h,m.before)==stock[m.before]) return h;
    return required_before(h,m);
}

// Required attacking material after a mating check. Giving away a
// spare piece must never create a new interposition.
inline Hand need_for_blocks(const Board& b) {
    Hand h = b.hand[Attack];
    if (!h) return 0;
    Bits ch = b.checkers(Defend);
    if (many(ch) || !table::between[b.king[Defend]][first(ch)]) return 0;
    for (int p = Pawn; p <= Rook; ++p)
        if (b.hand[Defend] & field(p)) h &= ~field(p);
    return h;
}


// Back up displaced checks when a proof line will be needed. The first
// strategy in a long minimisation can also leave a copy of its checks.
// These records never contribute to DFPN decisions.
struct Archive {
    static constexpr std::size_t capacity = 1u<<18;
    static constexpr std::size_t check_capacity = 1u<<22;
    // The bucket supplies the low bits of the key. Store the link in
    // their place, with four more bits above the hand. Keep the full
    // rank, move (including its flags) and prefix restriction intact.
    static constexpr unsigned small = capacity/16, large = check_capacity/16;
    struct Record {
        Key tag;
        Hand data;
        std::uint16_t len, best;
        static constexpr Hand fixed = 1u<<31;
        void link(unsigned buckets, unsigned prev) {
            assert(prev<16*buckets);
            tag = (tag & ~Key(buckets-1)) | (prev & (buckets-1));
            data = (data & (Slot::HandMask|fixed)) | (prev/buckets)<<27;
        }
        unsigned previous(unsigned buckets) const {
            return (unsigned(tag) & (buckets-1)) | (((data>>27)&15)*buckets);
        }
    };
    static_assert(sizeof(Record)==16 && Slot::HandMask==(1u<<27)-1);
    std::vector<Record> records;
    std::vector<unsigned> top;
    bool enabled = false, checks_only = false;
    void clear_records() {
        checks_only = false;
        records.clear();
        top.clear();
    }
    void reset() {
        enabled = false;
        clear_records();
    }
    // A legal mate from an attack node takes an odd number of plies.
    // Defensive replies can be regenerated, and a mate in one is cheap
    // to recover. Under pressure keep the other checks in insertion
    // order, including all hand restrictions and duplicate keys.
    static bool costly(int plies) { return plies>1 && (plies&1); }
    void retain_checks() {
        // Recover the exact key from each chain before changing the
        // bucket count. Rebuild in insertion order after compaction.
        for (unsigned bucket=0; bucket<small; ++bucket) {
            for (unsigned i=top[bucket]; i;) {
                auto& r = records[i-1];
                i = r.previous(small);
                r.tag = (r.tag & ~Key(small-1)) | bucket;
            }
        }
        checks_only = true;
        std::erase_if(records,[](const Record& r){ return !costly(r.len); });
        top.assign(large,0);
        unsigned count = 0;
        for (auto& r : records) {
            auto& head = top[r.tag&(large-1)];
            r.link(large,std::exchange(head,++count));
        }
    }
    // A long search may find its most expensive checks after the
    // archive fills. Replace a shallow record in this bucket only.
    // Its index supplies part of the key and must stay on the chain.
    void replace(Key key, Value v) {
        const auto buckets = unsigned(top.size());
        Record* slot = nullptr;
        for (unsigned i=top[key & (buckets-1)]; i; i=records[i-1].previous(buckets)) {
            Record& r = records[i-1];
            if (!((r.tag^key) & ~Key(buckets-1)) && (r.data & Slot::HandMask)==v.hand &&
                bool(r.data & Record::fixed)==bool(v.hi)) {
                if (r.len<=v.len) return;
                slot = &r;
                break;
            }
            if (r.len<v.len && (!slot || r.len<slot->len)) slot = &r;
        }
        if (!slot) return;
        const auto prev = slot->previous(buckets);
        *slot = {key,v.hand|(v.hi ? Record::fixed : 0),v.len,v.best};
        slot->link(buckets,prev);
    }
    void store(Key key, Value v) {
        if (enabled && !checks_only && records.size()>=capacity) retain_checks();
        if (enabled && checks_only) {
            if (!costly(v.len)) return;
            if (records.size()>=check_capacity) return replace(key,v);
        } else if (records.size()>=capacity) return;
        append(key,v);
    }
    void append(Key key, Value v) {
        assert(!(v.hand & ~Slot::HandMask));
        if (top.empty()) top.resize(small);
        unsigned buckets = unsigned(top.size());
        auto& i = top[key & (buckets-1)];
        records.push_back({key,v.hand|(v.hi ? Record::fixed : 0),v.len,v.best});
        records.back().link(buckets,i);
        i = unsigned(records.size());
    }
    Value find(Key key, Hand h, int left, bool exact) const {
        unsigned buckets = unsigned(top.size());
        if (!buckets) return Value::estimate(1,1,h);
        for (unsigned i=top[key & (buckets-1)]; i; i=records[i-1].previous(buckets)) {
            const auto& r = records[i-1];
            Hand hand = r.data & Slot::HandMask;
            if (((r.tag^key) & ~Key(buckets-1)) || r.len>left) continue;
            if (hand==h || (!exact && !(r.data & Record::fixed) && covers(h,hand)))
                return Value::win(hand,r.len,r.best);
        }
        return Value::estimate(1,1,h);
    }
};

struct Path {
    struct Node {
        Key key;
        Hand hand;
        std::uint32_t id;
        int prev;
    };
    Node data[MaxPly+1]{};
    int top[4096]{};
    std::uint32_t next = 0;
    void clear() { std::memset(top,0,sizeof(top)); }
    void push(int ply, Key key, Hand h, Table& table) {
        int& i = top[key & 4095];
        if (next == std::numeric_limits<std::uint32_t>::max()) [[unlikely]] {
            // Reusing a stale anchor could make a conditional loss look
            // unconditional in a different subtree. Live stack values
            // use ply indices, so only the table needs invalidation.
            table.discard_conditional();
            next = 0;
            for (int j=0; j<ply; ++j) data[j].id = ++next;
        }
        data[ply] = {key,h,++next,i};
        i = ply+1;
    }
    void pop(int ply) {
        const Node& n = data[ply];
        top[n.key & 4095] = n.prev;
    }
    bool possible(Key key) const { return top[key & 4095] != 0; }
    int repeat(Key key, Hand h, bool exact) const {
        for (int i = top[key & 4095]; i; i = data[i-1].prev) {
            const Node& n = data[i-1];
            if (n.key == key && (exact ? n.hand==h : covers(n.hand,h))) return i-1;
        }
        return -1;
    }
};

struct PrefixOverlap {};

// During alternative checking, the fixed prefix may never be revisited.
// A separate key namespace per prefix keeps conditional results local.
// In ordinary alternative checking a different hand is never banned.
// The separate joint proof scout deliberately bans a downward-closed
// set. Only in that scout can we use hand dominance on restricted losses.
struct History {
    struct Node { Key key; Hand hand; int prev; };
    Node nodes[MaxPly+1]{};
    int top[8192]{};
    Key salt = 0;
    Key epoch = 0;
    int end = -1;
    // Set only after verifying optimal play and a finish without
    // surplus. Arbitrary prefixes (including unfinished drafts) carry
    // no information about the value of any of their positions.
    int verified = 0;
    // An immutable history before a suffix being verified. Unlike
    // the prefix of a particular alternative it is present even when
    // testing the main line, choosing a tie or starting a new pass.
    std::shared_ptr<const History> prior;
    // For a completely isolated trial we can use ordinary hand
    // dominance if *no* visited board even occurs in the prefix.
    // Inspect every legal edge, including unchosen ones. A collision
    // aborts the entire trial, not just the innermost scout.
    const History* watch = nullptr;
    void inspect(Key plain) const {
        if (watch->covering(plain,0,watch->end)>=0) throw PrefixOverlap{};
    }
    void inspect_moves(const Board& b, Side turn, const MoveList& list) const {
        inspect(position_key(b.key^salt,turn));
        for (Move m : list)
            inspect(position_key(b.key_after(turn,m)^salt,other(turn)));
    }
    StateKey target{};
    Key attempts = 0;
    static constexpr Key multiplier = 0xb7afc6a8b23d6df5ULL;
    void reset(Key line = 0) {
        std::memset(top,0,sizeof(top));
        verified = 0;
        epoch = line;
        set(-1);
    }
    void set(int i) {
        end = i;
        salt = i<0 ? 0 : (epoch*MaxPly+i+1)*multiplier;
    }
    // A single temporary restriction, independent of any supplied line.
    // Allocate its keys from the opposite end of the prefix namespace.
    void avoid(StateKey p) {
        assert(end<0);
        end = MaxPly;
        salt = -++attempts * multiplier;
        target = {p.key ^ salt,p.hand};
    }
    bool avoiding() const { return end==MaxPly; }
    void avoid_prefix() {
        assert(end<0);
        end = MaxPly+1;
        salt = -++attempts * multiplier;
    }
    bool prefix_probe() const { return end==MaxPly+1; }
    bool restricted() const { return end>=0 || prior!=nullptr; }
    bool exact_only() const { return restricted() && !prefix_probe(); }
    int earlier(Key key, Hand h) const {
        if (watch) inspect(key);
        return prior ? prior->find(key,h,prior->end) : -1;
    }
    void load(std::span<const Board> prefix, Side next) {
        if (prefix.size()>=MaxPly) throw std::invalid_argument("prefix too long");
        int n = int(prefix.size());
        for (int i=0; i<n; ++i) {
            Side side = (n-i)%2 ? other(next) : next;
            add(i,position_key(prefix[i].key,side),prefix[i].hand[Attack]);
        }
        set(n-1);
    }
    int remaining() const {
        return end>=0 && end<verified ? verified-end : 0;
    }
    // In verification pass two, every forbidden predecessor needs at
    // least remaining() plies. At least two plies farther down the
    // optimal line even the attack just after a free interposition
    // would have to finish earlier than that. Use both hands exactly.
    int suffix(Key salted, Hand h) const {
        if (!remaining()) return -1;
        int j = find(salted^salt,h,verified);
        return j>=end+2 ? verified-j : -1;
    }
    void add(int i, Key key, Hand hand) {
        int& t = top[key & 8191];
        nodes[i] = {key,hand,t};
        t = i+1;
    }
    int find(Key key, Hand hand, int until) const {
        for (int i = top[key & 8191]; i; i = nodes[i-1].prev) {
            const auto& n = nodes[i-1];
            if (i-1 <= until && n.key == key && n.hand == hand) return i-1;
        }
        return -1;
    }
    int covering(Key key, Hand hand, int until) const {
        for (int i = top[key & 8191]; i; i = nodes[i-1].prev) {
            const auto& n = nodes[i-1];
            if (i-1 <= until && n.key == key && covers(n.hand,hand)) return i-1;
        }
        return -1;
    }
    bool banned(Key key, Hand h) const {
        if (earlier(key^salt,h)>=0) return true;
        if (end<0) return false;
        if (avoiding()) return target.key==key && target.hand==h;
        return find(key^salt,h,end) >= 0;
    }
    // A physical proof can be replayed with more material only if no
    // change of hands on its way could make an earlier position recur.
    bool prefix_board(Key key) const {
        Key plain = key^salt;
        return (end>=0 && covering(plain,0,end)>=0) ||
               (prior && prior->covering(plain,0,prior->end)>=0);
    }
};

struct Item {
    Move move;
    Value val;
    int order;
};
struct Frame {
    // A long chase usually has very few legal moves. Keep these children
    // together and allocate storage for wider branches only when needed.
    static constexpr int Small = 16;
    alignas(64) Item local[Small];
    std::unique_ptr<Item[]> wide;
    std::unique_ptr<MoveList> list;
    Item* children(int count) {
        if (count<=Small) return local;
        if (!wide) wide.reset(new Item[MaxMoves]);
        return wide.get();
    }
    MoveList& moves() {
        if (!list) list.reset(new MoveList);
        return *list;
    }
};
struct Stop { const char* reason; };
struct CheckHints;
struct Budget {
    // Independent tables within this request may share move-ordering
    // statistics. TrialBudget copies this handle, never a proof.
    std::shared_ptr<CheckHints> scout_hints;
    Limits limits;
    Stats stats;
    // Each fresh set of tables starts its own sampling cadence. Keep
    // resource accounting and progress cumulative over all such passes.
    struct Origin {
        std::uint64_t nodes, bounded, tests, cuts;
    } origin{};
    Clock::time_point start, deadline;
    int scout_depth = MaxPly;
    using Observer = std::function<void(const Stats&, const Progress&)>;
    const Observer* observer = nullptr;
    Progress progress{};
    // A checked root is removed while verifying its attacking continuation.
    // The GUI always numbers moves from the original position.
    int line_offset = 0;
    std::span<const Move> guide{};
    // The line under construction during optimal play, or the complete
    // tied candidate under inspection during verification.
    const std::vector<Move>* candidate = nullptr;
    Move initial_reply{};
    std::uint64_t interval = 0, next_report = 0;
    void mark(const char* phase, int ply = 0, Move main = {}, Move branch = {}) {
        if (!observer) return;
        progress.phase = phase;
        progress.ply = ply ? ply+line_offset : 0;
        progress.main = main;
        progress.branch = branch;
    }
    // Expose the move actually being tried at the announced position.
    // Keep it through nested searches and restore it on a local cutoff.
    struct TrialMove {
        Move* slot;
        ~TrialMove() { if (slot) *slot = {}; }
    };
    [[nodiscard]] TrialMove trial(const Board& b, Move m) {
        if (!observer) return {nullptr};
        bool bound = progress.bound_ply!=0;
        auto& move = bound ? progress.bound_trial : progress.branch;
        if (move || b.search_ply+1!=(bound ? progress.bound_ply : progress.ply)) return {nullptr};
        move = m;
        return {&move};
    }
    std::uint64_t depth_after = 0;
    void init(Limits lim) {
        scout_hints.reset();
        limits = lim;
        stats = {};
        origin = {};
        scout_depth = MaxPly;
        start = Clock::now();
        deadline = start + std::chrono::milliseconds(std::clamp<std::int64_t>(lim.millis,0,864000000));
    }
    void visit(int ply, const Board* position = nullptr) {
        if (ply >= MaxPly) [[unlikely]] throw Stop{"depth"};
        if (limits.nodes && stats.nodes >= limits.nodes) [[unlikely]] throw Stop{"nodes"};
        if ((stats.nodes++ & 1023) == 0) {
            if (observer && interval && stats.nodes>=next_report) {
                next_report += interval;
                progress.depth = ply;
                progress.max_depth = std::max({progress.max_depth,stats.depth,ply});
                // A variation can start several fresh searches at local ply zero.
                // For work on proof trees without a board, use the branch point.
                const int branch = progress.bound_ply ? progress.bound_ply : progress.ply;
                progress.root_depth = position ? std::max(0,position->search_ply)
                                               : std::max(0,branch-1)+ply;
                (*observer)(snapshot(),progress);
            }
            if (stats.depth>scout_depth && stats.nodes>=depth_after) throw Stop{"depth"};
            if (limits.millis && Clock::now() >= deadline) throw Stop{"time"};
            if (limits.stop && limits.stop->load(std::memory_order_relaxed)) throw Stop{"stop"};
        }
        stats.depth = std::max(stats.depth,ply);
    }
    Stats snapshot() const {
        Stats s = stats;
        s.ms = std::chrono::duration<double,std::milli>(Clock::now()-start).count();
        return s;
    }
    void new_pass() {
        origin = {stats.nodes,stats.bounded,stats.return_tests,stats.return_cuts};
    }
};

// An independent table has its own sampling cadence. Deadlines, work
// and progress reporting must span all passes, even interrupted ones.
struct TrialBudget {
    Budget& parent;
    Budget& child;
    TrialBudget(Budget& outer, Budget& trial) : parent(outer), child(trial) {
        child = parent;
        child.new_pass();
    }
    ~TrialBudget() {
        child.origin = parent.origin;
        parent = child;
    }
};
// Score increases with the defender's success. A surplus wins ties
// for the attacker. No floating point or negative fractional plies.
constexpr int Infinity = 30000;
constexpr int score(int plies, bool surplus = false) { return 2*plies - int(surplus); }
constexpr int length(int v) { return (v+1)/2; }
constexpr int ending(const Board& b) { return b.hand[Attack] ? -1 : 0; }

// After the original checker takes a blocking drop next to the king,
// the king may be able to take it back. A short recapture variation
// may use the extra piece. A lower-bound proof must allow for that
// possibility even before the main resistance has been determined.
inline bool recapturable(const Board& b, int checker, Move take) {
    return take.from()==checker && distance(b.king[Defend],take.to())==1 &&
           !b.attackers(take.to(),Attack,b.occupied ^ bit(b.king[Defend]));
}

inline bool same_position(const Board& a, const Board& b) {
    return a.key == b.key && a.hand[Attack] == b.hand[Attack] &&
           a.hand[Defend] == b.hand[Defend] && std::equal(a.cell,a.cell+81,b.cell);
}

// A hypothesis about one interval of a supplied line. While checking
// an attack at 'at', a return can move 'first' farther towards the root.
// No hypothesis may survive the call to prove_line_bounds().
struct LineProof {
    int first, last, at, full;
    // A detour from 'last' can afford a weaker lower bound on the
    // earlier positions. All earlier claims shift by the same amount.
    int reduction = 0;
    int slack = Infinity;
    // A long return near the end of a line may only need a very weak
    // bound on a distant predecessor. In that mode, at and all later
    // claims are frozen. Earlier requests only grow, starting at -1
    // (the universal lower bound, even for mate with a surplus).
    std::span<std::int16_t> requests{};
    // A separate scout may ask for bounds just where a rival check
    // rejoins the prefix. None of these bounds is assumed afterwards.
    struct Returns {
        int first = MaxPly, last = -1, total = -1;
        void record(int j, int minimum) {
            if (minimum<=-1) return;
            first = std::min(first,j);
            last = std::max(last,j);
            total = std::max(total,minimum+score(j));
        }
    };
    Returns* returns = nullptr;
    bool attacking() const { return !(at&1); }
    int claim(int j) const {
        if (!requests.empty() && j<=last) return requests[j];
        return full-score(j)-(j<last ? reduction : 0);
    }
    bool supports(int j, int minimum) const {
        return minimum<=claim(!requests.empty() && j<at ? at : j);
    }
    void require(int j, int minimum) {
        assert(j<=last && supports(j,minimum));
        if (!requests.empty()) {
            if (j>=at || minimum<=requests[j]) return;
            // The next position backs the recorded reply after paying
            // one ply. Stop when its obligation is already strong enough.
            // A free pair has a separate, undiscounted test.
            first = std::min(first,j);
            for (; j<at && minimum>requests[j]; ++j, minimum-=2)
                requests[j] = std::int16_t(minimum);
            return;
        }
        first = std::min(first,j);
        if (at==last && j<last) slack = std::min(slack,claim(j)-minimum);
    }
    static Value tentative(int limit);
    static int credited(std::span<const Move> replies);
    static int origin(int size, int limit) {
        // At the scout root the first check is already played.
        // At j <= origin + credit, the proved 2*(size-j) is strictly
        // greater than limit - 2*(credit-1), even for an odd limit.
        assert(limit>=0);
        return size-limit/2-2;
    }
    Value rejoin(const History&, Key key, Hand h, std::span<const Move> replies);
    static constexpr Hand Tag = 1u<<5;
    static_assert((Guard & Tag) == Tag);
};

// A defensive variation can skip a sacrifice and reach a later diagram
// with more material. The score is not monotone under the real rules.
// The index only suggests a suffix to solve with the new hand.
struct Shift {
    int index;
    Board position;
    int original; // Proved score with the original hand, never the shifted score.
    int limit;    // Required upper bound with the actual hand.
};

struct Interval {
    Key key;
    Hand hand;
    std::int16_t low, high; // inclusive bounds on the minimax value
    std::uint16_t best;
    std::uint16_t effort;
    std::int16_t at; // threshold for the provisional proof numbers
    std::int16_t reserved;
    PN pn, dn;
    bool matches(Key k, Hand h) const { return key==k && hand==h && effort; }
};
static_assert(sizeof(Interval) == 32);
struct Bounds {
    Interval* data = nullptr;
    std::size_t mask = 0, capacity = 0, used = 0;
    Bounds() = default;
    Bounds(Bounds&& b) noexcept { swap(b); }
    Bounds& operator=(Bounds&& b) noexcept { swap(b); return *this; }
    ~Bounds() { release(); }
    void swap(Bounds& b) noexcept {
        std::swap(data,b.data);
        std::swap(mask,b.mask);
        std::swap(capacity,b.capacity);
        std::swap(used,b.used);
    }
    void release() {
        if (data) blocks().give(data,capacity*sizeof(Interval),(mask+1)*sizeof(Interval),false);
        data = nullptr;
        mask = capacity = used = 0;
    }
    void reset(std::size_t bytes, bool small = false) {
        const std::size_t initial = small ? 4096 : 65536;
        if (bytes && data && capacity==std::bit_floor(bytes/sizeof(Interval)) && mask<65536) {
            std::memset(data,0,(mask+1)*sizeof(Interval));
            used = 0;
            mask = std::min(capacity,initial)-1;
            return;
        }
        release();
        if (!bytes) return;
        const auto n = std::bit_floor(bytes/sizeof(Interval));
        assert(n>=2);
        // Each pair is in one cache line. Unused pages are not touched.
        data = static_cast<Interval*>(blocks().take(n*sizeof(Interval),false));
        capacity = n;
        mask = std::min(capacity,initial)-1;
    }
    static Key index(Key key, Hand hand) {
        return key ^ (0xd1b54a32d192ed03ULL * hand);
    }
    Interval& get(Key key, Hand hand) {
        // The low bit selects the preferred way. On collision retain the
        // more expensive proof. Growing preserves both ways in each half.
        auto i = index(key,hand)&mask;
        auto& a = data[i];
        if (a.matches(key,hand)) return a;
        auto& b = data[i^1];
        if (b.matches(key,hand)) return b;
        return b.effort < a.effort ? b : a;
    }
    void grow() {
        auto n = mask+1;
        if (n >= capacity) return;
        for (std::size_t i = 0; i < n; ++i) {
            auto& e = data[i];
            if (e.effort && (index(e.key,e.hand)&n)) {
                data[i+n] = e;
                e.effort = 0;
            }
        }
        mask = n*2-1;
    }
};

inline bool horses_and_dragon(const Board& b) {
    auto promoted = b.pieces[Attack][King];
    return many(b.pieces[Attack][Bishop]&promoted) && (b.pieces[Attack][Rook]&promoted);
}
struct LinePoint { Key key; Hand hand; Move move; };
bool bishop_block(std::span<const LinePoint>, int);

}  // namespace search

// Hints for stepping through a diagram in a GUI. No engine, raw TT,
// disproof, analysis bound or game history survives in this object.
struct Solver::Checks : search::Archive {
    search::Value hint(const Board&, Side, int left) const;
};

struct Solver::Impl {
    struct Proof;
    // A checked root can reuse a full strategy once every reachable
    // return to the supplied prefix has been ruled out.
    struct CheckedProof {
        std::shared_ptr<Proof> graph;
        int root = 0;
    };
    struct Refutation;
    struct EscapeSet;
    struct ResistanceSet;
    struct Alternative;
    struct Guidance;
    static bool few_slider_drops(const Board& b);
    static constexpr int DropProbe = 2'500'000;
    struct EscapePoint { Board position; Move reply; };
    // A closed set is proved without reference to the caller's prefix.
    // Replay must expand its members and only mark genuine prefix hits.
    struct EscapePlan {
        const search::History* prefix = nullptr;
        std::vector<EscapePoint> replies;
        bool pawn_chase = false;
    };
    static bool many_drops(const Board& b) {
        auto h = b.hand[Attack];
        return number(h,Pawn)>=3 && search::nonpawn_count(h)>=4 &&
               !number(h,Bishop) && !number(h,Rook) && count(b.occupied)<=12;
    }
    Move split_flights(const Board&, int effort, EscapePlan* = nullptr);
    Move pawn_chase_flight(const Board&, EscapePlan*);
    void replay_escape(Board, Side, search::Value, const EscapePlan&);
    std::unique_ptr<Impl> escape_root(const Board&, Side, int effort, EscapePlan&, search::Value&,
                                      const search::History::Node* parent);
    Move distant_escape(const Board&, search::StateKey parent);
    std::vector<Board> checked_escapes;
    // Keep a few expensive, prefix-independent tactical disproofs
    // through the two passes of one line verification.
    std::vector<Board> open_escapes;
    // A failed private search must not spend its entire allowance
    // again just because a proof-number threshold changed.
    std::vector<search::StateKey> tried_escapes;
    // These disproofs forbid the exact parent of a deviation. Unlike
    // open_escapes, they cannot be used at the child in isolation.
    struct ForcedCheck { Board parent; Move main; };
    std::vector<ForcedCheck> forced_checks;
    // Members of the last independently proved lance exchange. Their
    // common lower bound can also help before a rook sacrifice.
    struct LanceBound {
        struct Lower { search::StateKey pos; int plies; };
        std::vector<search::StateKey> positions;
        // Score bounds obtained while a rook was still available.
        // Unlike positions, these may have different horizons.
        std::vector<Lower> preceding;
        int score = 0;
    } lance_bound;
    search::Archive archive;
    search::Table table;
    search::Path path;
    search::History history;
    Move search_path[MaxPly]{};
    search::Budget budget;
    search::Bounds bounds;
    search::WindowPath window_path;
    search::LineProof* joint = nullptr;
    bool long_line = false;
    // Only active while proving an unrestricted guide from the leaves.
    // Never use the progress display to select a search strategy.
    struct Guide {
        int plies = 0;
        int extra_nodes = 0;
    } refinement;
    // Kept across fresh_scores(), including the first pass before any
    // delayed circuit has been detected and the real-game rechecks.
    bool checking_retraces = false;
    int defence_at = -1, supplied_length = 0;
    bool trying_window = false, replaying = false, comparing_blocks = false;
    // Switch from the outer proof to an independent candidate line.
    // Key salts used in either line must never be issued a second time.
    struct SideLine {
        Impl& engine;
        std::unique_ptr<search::History> previous;
        bool was_replaying, was_long;
        explicit SideLine(Impl& e)
            : engine(e), previous(std::make_unique<search::History>(e.history)),
              was_replaying(e.replaying), was_long(e.long_line) {
            // A fixed history before both lines remains in force. Only
            // the positions of the line being replaced can be discarded.
            assert(!e.joint && e.history.end<0 && e.defence_at<0);
            e.replaying = true;
            e.history.reset();
        }
        ~SideLine() {
            previous->attempts = engine.history.attempts;
            engine.history = *previous;
            engine.replaying = was_replaying;
            engine.long_line = was_long;
        }
    };
    // Use an unused guard bit only in the interval table. The regular
    // DFPN table always sees the actual hand.
    Hand window_hand(Hand h) const { return joint ? h | search::LineProof::Tag : h; }
    // Only for fixed-line scoring. A lookup also checks the entire board
    // and both hands. Legal proof searches continue to see all replies.
    struct Retraced {
        Board pos;
        Bits squares;
        bool tested = false;
        std::vector<Move> longer{};
    };
    std::vector<Retraced> retraced;
    using Loop = Verification::RetraceLoop;
    struct LoopTrial {
        int ply;
        Move drop;
        // Points into the immutable loops from previous verification passes.
        std::span<const Move> guide;
        // The stalled defence can occur later than this trial's own return.
        int through = 0;
    };
    void prepare_retraces(Board, std::span<const Move>, Side = Attack);
    struct PawnCircuit {
        Move drop{};
        std::vector<Move> guide;
    };
    static PawnCircuit pawn_circuit(Board, std::span<const Move>);
    struct PawnReturn;
    void prepare_pawn_returns(Board, std::span<const Move>, Verification&);
    LoopTrial suggest_retrace(const Board&, Move principal, int target, std::span<const Loop>,
                              std::span<const Move>);
    LoopTrial covering_retrace(const Board&, const Board& start, std::span<const Loop>,
                               std::span<const Move>);
    void related_retraces(std::span<const Move>, std::span<const Retraced>, std::vector<Loop>&,
                          std::span<const Move> guide, int through);
    int check_laps(Board after, std::span<const Move> proposal, bool virtual_take);
    bool explain_laps(const Board&, std::span<const Move>, Notice&);
    struct ExtensionTrial { Board end; std::vector<Move> line; };
    std::vector<Verification::RetraceLoop> trace_loops(
        Board, Move, int ply, std::span<const Move> via,
        std::span<const Verification::RetraceLoop> prior, std::span<const Move> guide = {},
        std::span<const Move> recorded = {}, int limit = MaxPly-1,
        std::vector<ExtensionTrial>* extensions = nullptr);
    int discounted_groups() const;
    bool add_retrace(const Board&, Move drop);
    Bits retraced_squares(const Board&, int ply = 0);
    // The real game discounts a two-ply extension on its exact board
    // and hands. In a lower-bound proof remove it on every hand of
    // that board, so a stronger attacker cannot regain the defence.
    bool longer_reply(const Board& b, Move m) const {
        if (retraced.empty()) return false;
        const bool relaxed = joint || history.avoiding() || history.prefix_probe();
        if (history.end>=0 && !relaxed) return false;
        Key key = b.key ^ history.salt;
        auto it = std::lower_bound(retraced.begin(),retraced.end(),key,
                                  [](const Retraced& r, Key k) { return r.pos.key<k; });
        for (; it!=retraced.end() && it->pos.key==key; ++it) {
            if (it->longer.empty() || (!relaxed && !search::same_position(it->pos,b))) continue;
            if (std::find(it->longer.begin(),it->longer.end(),m)!=it->longer.end()) return true;
        }
        return false;
    }
    void filter_retraces(const Board& b, MoveList& moves, int ply) {
        if (retraced.empty() || rules==Rules::Legal || !moves.size) return;
        moves.size = int(std::remove_if(moves.begin(),moves.end(),
            [&](Move m) { return longer_reply(b,m); }) - moves.begin());
        if (!moves.size || !moves.moves[moves.size-1].is_drop()) return;
        if (Bits ignored = retraced_squares(b,ply)) {
            moves.size = int(std::remove_if(moves.begin(),moves.end(),[&](Move m) {
                return m.is_drop() && (ignored & bit(m.to()));
            }) - moves.begin());
        }
    }
    void window_moves(const Board& b, Side turn, MoveList& moves, int ply = 0) {
        generate(b,turn,moves);
        if (turn==Defend) filter_retraces(b,moves,ply);
    }
    int frame_offset = 0; // live minimax frames below a short proof search
    bool direct_window = false; // use the bounded search without unrestricted probes
    // Move ordering for one independent score comparison on an open board.
    // Different hands often lead back to the same king square. Reuse which
    // moves worked there, never the result or the proof numbers.
    struct WideOrder {
        struct Frequency {
            std::uint16_t visits = 0, cuts = 0;
        };
        std::uint16_t killer[2][81][2]{};
        Frequency frequency[2][81][81]{};
        int bonus(Board& b, Side side, Move m, int limit, bool regular) const;
        void update(int king, Side side, Move m, bool good);
    };
    std::unique_ptr<WideOrder> wide_window;
    search::Value six_ply(Board&, int limit, int ply, const MoveList&, Bits);
    static constexpr int CheckScout = 524'288;
    bool short_solution(const Board&, Side, int ceiling, Result&, int nodes = 4*CheckScout);
    int probe_nodes = 0; // shared allowance for the immediate children of a direct window
    bool open_kings = false;
    // In a short window a disproof needs only a few successful escapes.
    // With a prefix, keep the earlier scout. A disproof for all lengths
    // can distinguish a forced return from just missing the ply cap.
    bool short_chase(int limit) const {
        return limit < search::score(16) ||
               (limit < search::score(22) && !checking_retraces && !history.restricted()) ||
               (open_kings && limit <= search::score(28));
    }
    bool fold_checks = false;
    Rules rules = Rules::Tsume;
    // Only the piece giving check can neutralise a block in standard
    // play. A discovered check belongs to the exposed slider.
    Bits neutral_origins(const Board& checked) const {
        return rules==Rules::Thematic ? checked.side[Attack] : checked.checkers(Defend);
    }
    Key next_line = 0;
    bool transfer_prefix_wins() const {
        return !history.verified && history.end<MaxPly;
    }
    void generate(const Board& b, Side s, MoveList& list) const {
        b.generate(s,list);
        if (history.watch) history.inspect_moves(b,s,list);
    }
    std::unique_ptr<search::Frame> stack[MaxPly];
    // DFPN copies all moves into the current frame before it recurses.
    // Both searches consume every prefetched key before their first
    // descent. These two scratch buffers are shared across all depths.
    MoveList generated;
    Key child_keys[MaxMoves];
    explicit Impl(int mb) : table(mb) {}
    search::Frame& frame(int ply) {
        if (!stack[ply]) [[unlikely]] stack[ply].reset(new search::Frame);
        return *stack[ply];
    }
    void start(const Board& pos, Limits limits, bool analytical = false, Rules r = Rules::Tsume) {
        rules = r;
        joint = nullptr;
        long_line = false;
        defence_at = -1;
        trying_window = replaying = comparing_blocks = false;
        frame_offset = 0;
        direct_window = false;
        fold_checks = false;
        wide_window.reset();
        probe_nodes = 0;
        open_kings = pos.king[Attack]!=None && count(pos.occupied)<24;
        budget.init(limits);
        archive.reset();
        checked_escapes.clear();
        open_escapes.clear();
        tried_escapes.clear();
        forced_checks.clear();
        lance_bound.positions.clear();
        lance_bound.preceding.clear();
        if (!analytical) bounds.reset(0);
        table.reset(analytical);
        path.next = 0;
        if (analytical) bounds.reset(std::min(std::size_t(128)<<20,
                                            table.capacity*sizeof(search::Bucket)));
        path.clear();
        history.prior.reset();
        history.watch = nullptr;
        next_line = 0;
        history.reset();
        // Keep temporary restrictions distinct across lines sharing this
        // table, but independent of previous problems in the same batch.
        history.attempts = 0;
        retraced.clear();
    }

    search::Value probe(Key key, Hand h, int ply, search::PN pn = 1, search::PN dn = 1);
    search::Value probe_child(Key key, Hand h, int ply, search::PN pn, Move candidate, bool restricted);
    void save(Key key, const search::Value& v, int ply, std::uint64_t effort);
    enum class Pass { General, Direct, Virtual, Restart, Tactical, Main };
    template<Side S, Pass P = Pass::General>
    search::Value dfpn(Board& b, int ply, search::PN thp, search::PN thd, bool symmetric = false,
                       search::CheckHints* hints = nullptr);
    template<Pass P> bool scheduled() const { return false; }
    static void exclude(const Board&, Side, MoveList&) {}
    static void mark_exclusion(const Board&, Side, Hand, search::Value&) {}
    search::Value root_passes(Board& b, Side turn, search::PN threshold);
    search::Value main_passes(Board&, Side, std::shared_ptr<search::CheckHints>&, std::uint64_t);
    search::Value search_root(Board& b, Side turn);
    search::Value initial_proof(Board& b, Side turn, bool limited = false);
    void confirm_prefix(Board, Side, search::Value, const search::History*, CheckedProof&,
                        const Checks* = nullptr);
    void retain_strategy(Board, search::Value, search::Archive& retained);
    bool repair_strategy(Board, std::span<const Move> hint, int target, int block = -1,
                         search::PN sibling_cap = 0, std::vector<Move>* earlier_replies = nullptr);
    bool sparse_upper(const Board&, int target);
    Move tactical_escape(Board, bool direct = false);
    // A refuted suffix can make further work on a supplied line
    // unproductive. In that case request an ordinary root search.
    bool seed_line(Board b, Side turn, std::span<const Move> hint);
    void seed_diagonal(const Board&, std::span<const search::LinePoint>, int);
    void seed_diagonal_pair(const Board&, std::span<const search::LinePoint>, int);
    bool start_diagonal(const Board&, std::span<const search::LinePoint>);
    void seed_file(const Board&, std::span<const search::LinePoint>, int, int levels = 2);
    void seed_escapes(Board, std::span<const Move> replies);
    void try_promotion(Board, std::span<const Move> line);
    search::Value scout(Board b, Side turn, int ply, int nodes, search::PN threshold,
                        int horizon = 0);
    bool escapes(Board b, int plies = 0, int cap = 0);
    bool quick_win(Board, int limit, int effort, Move placement = {},
                   std::span<const Move> continuation = {});
    bool placement_window(Board&, int limit);
    bool next_placement(Board, int limit, Move placement, std::span<const Move>);
    std::optional<bool> placement_after_drop(Board main, Board other, Move placement,
                                            std::span<const Move> line, int at, Notice* witness);
    bool resists(Board&, Move defence, int limit);
    // Keep the actual winning strategy until all bounded comparisons
    // are finished. We may need a different defence from the example.
    struct Cursor {
        std::shared_ptr<Proof> proof;
        int id = 0;
        // A physical strategy remains an upper bound after discounting
        // defences. Keep just its moves and bounds for historical scoring.
        Result physical{};
        std::vector<int> upper{};
        struct Branch { Move move; int child, upper; };
        int upper_bound(int node, Side, Hand attack, Hand defence, int ply) const;
        std::vector<Branch> branches(const Board&, Side, int node, int ply) const;
    };
    void recover(Board, Side, search::Value, Result&, ProofLine, std::vector<int>* upper = nullptr,
                 Cursor* = nullptr, CheckedProof* = nullptr, Previous* = nullptr);
    void refute(Board&, Side, search::Value, const EscapePlan* plan = nullptr);
    search::Value restore_check(Board b, int remaining, int base);
    void audit_escape(Board&, std::span<const EscapePoint>);
    std::uint16_t restore_reply(Board& b, int ply);
    bool can(Board&, Side, int limit, int ply, std::uint16_t* witness = nullptr);
    search::Value at_limit(Key, Hand, Side, int limit, search::PN pn, search::PN dn);
    void store_limit(Key, Hand, int limit, const search::Value&, std::uint64_t effort);
    search::Value last_check(Board&, const MoveList&, int limit, int ply);
    template<Side S>
    search::Value bounded(Board&, int limit, int ply, search::PN, search::PN, int base,
                          search::StateKey parent = {});
    bool requires_return(Board, search::StateKey, search::Value proof, int limit, int ply,
                         bool early);
    int prove_line_bounds(Board, int last, std::span<const Move> line, int claim, bool entire = false,
                          int repeat_end = 0);
    void resist_sacrifice(const Board&, std::span<const Move> line, int goal);
    bool confirm_attack(const Board&, int at, std::span<const Move>, int claim, int& first,
                        bool try_real, std::uint16_t* witness = nullptr);
    bool resist_returns(const Board&, int at, std::span<const Move>, int claim);
    search::Value line_bound(Key, Hand, int limit);
    bool requires_prefix(Board, int effort = search::WideEscape);
    bool beyond_line(Board, int limit);
    bool split_attack(const Board&, int target, std::span<const Move>, std::uint16_t*, int depth = 0);
    void forcing_checks(const Board&, int target, std::uint64_t until);
    bool split_defence(Board&, int target, std::uint16_t*);
    bool check_defences(Board&, int at, Move principal, int value, bool* shortcut,
                        std::span<const Move> supplied = {}, std::uint16_t* witness = nullptr,
                        std::span<const Loop> known = {});
    bool shifted_upper(const search::Shift&, std::span<const Move>);
    bool capture_block_early(const Board&, Move drop, int at, int limit, std::span<const Move>);
    Move closer_check(Board, Move, int limit);
    bool reduce_ray(const Board&, int limit);
    // Interrupt only this attempt at the local cutoff. The caller supplies
    // its own board copy, since a stop skips undo(). An enclosing node or
    // time limit must always interrupt the whole operation.
    template<class Search>
    bool try_nodes(std::uint64_t allowance, Search&& search) {
        auto outer = budget.limits.nodes;
        auto cutoff = budget.stats.nodes+allowance;
        bool local = !outer || cutoff<outer;
        struct Reset {
            Limits& limits;
            std::uint64_t nodes;
            ~Reset() { limits.nodes = nodes; }
        } reset{budget.limits,outer};
        if (local) budget.limits.nodes = cutoff;
        try {
            search();
            return true;
        } catch (search::Stop stop) {
            if (!local || std::string_view(stop.reason)!="nodes") throw;
            path.clear();
            return false;
        }
    }
    template<Side S>
    std::optional<search::Value> try_window(Board, int limit, int ply, search::PN, search::PN,
                                             search::StateKey);
    search::Value free_capture(Board&, Move, int limit, int ply, search::PN, search::PN, int base,
                               bool& shared);
    // Limit only the first capture while explaining a thematic exemption.
    // The remaining game keeps its rules and its transposition table.
    struct BlockTake { Bits from; Move move{}; };
    bool neutral(Board&, Move drop, int limit, int ply, BlockTake* = nullptr, bool early = false);
    bool board_block_futile(const Board&, Move, int upper, int ply, BlockTake* = nullptr);
    bool shared_mate(Board& original, Board& after, Side turn, int value, int ply,
                     int from, int relocated, bool first_pair = false);
    bool blocks_are_futile(Board&, const MoveList&, Move drop, int base_lo, int base_hi, int ply,
                           BlockTake* = nullptr);
    void explain_blocks(Board, Side, int limit, Analysis&);
    bool prior_within(Board&, const MoveList&, int square, int limit, int ply);
    bool short_recapture(Board&, const MoveList&, Move, int low, int high, int limit, int ply);
    int optimal(Board&, Side, int upper, int ply = 0);
    bool root_window(Board&, Side, int limit, int* exact = nullptr);
    // Process the main line and at most two nested changes of defence.
    static constexpr int RefinementLevels = 3;
    void shorten_guide(Board, Side, Result&, std::vector<int>& upper);
    bool flight_bound(const Board&, int& guess, int high, Move& reply);
    bool fit_alternatives(Board&, Move principal, int target, bool pawn_block);
    bool refine_replies(Board&, Move principal, int target, int levels, std::uint16_t* witness = nullptr,
                        std::span<const Loop> known = {}, std::span<const Move> supplied = {});
    std::optional<bool> retry_blocks(const Board&, Move principal, int target, std::uint16_t* witness,
                                     std::span<const Loop>, std::span<const Move> supplied);
    void try_later_block(const Board&, std::span<const Move> route, int at, int target,
                         std::span<const Loop>, std::span<const Move> supplied);
    int reach_suffix(Board&, std::span<Move> route, int at, bool from_virtual);
    void follow_reply(Board, Move, int at, int target);
    int refine_proof(Board b, Side, search::Value root, int sufficient = -2, int levels = 0,
                     std::vector<Move>* verified = nullptr);
    int rival_score(const Board&, Move, int low, int high, int levels);
    bool fresh_upper(Board, int target, int nodes);
    bool fragment_within(Board, search::Value, int sufficient, int levels);
    bool reply_within(Board end, std::span<const Move>, std::span<const int> upper,
                      int sufficient, int levels, bool terminal = true);
    int tighten(Board terminal, std::span<const Move>, std::span<const int> upper);
    void store_exact(const Board&, Side, int value, std::uint16_t move);
    Move principal(Board&, Side, int exact, int ply, std::uint16_t prefer = 0);
    void exact_line(Board, Side, int value, Result&, std::span<const Move> verified = {});
    std::vector<Move> optimal_moves(Board&, Side, int value, Move confirmed = {});
    std::uint16_t hint(const Board&, Side);
    search::Value raw_value(const Board&, Side);
    bool futile(Board&, Move, int upper);
    bool futile(Board&, Move, int upper, bool& whole_square);
    enum class Continuation { CommonFinish, CommonPath, SameMoves, Join, JoinAll };
    bool same_continuation(Board&, Board&, Side, int value, int ply,
                           Continuation, Notice* pair = nullptr);
    bool same_choices(Board&, Board&, int value, Move main, Notice* witness,
                      Continuation = Continuation::CommonPath);
    bool equivalent(Board first, Board second, int expected,
                    Move main = {}, Notice* witness = nullptr);
    bool thematic_choice(Board branch, Board main, Move chosen, int expected,
                         bool scores_known, Notice&);
    void longer_nonpromotion(Board branch, int value, Notice&, bool explain);
    struct Alignment;
    std::vector<Move> rejoin_moves(Board&, Side, int value);
    bool tied_order(Board, const Board& goal, int value, std::span<const Move> main,
                    std::span<const Move> route, std::vector<Move>& witness);
    struct TiedMoves;
    bool rejoins(Board, std::span<const Move>, int at, int value, Notice&, bool same_score = false,
                 TiedMoves* shared = nullptr);
    bool check_detour(const Board&, std::span<const Move>, int at, Notice&);
    void fresh_scores(const Board&);
    int alternative_score(Board&, int upper);
    bool alternatives(Board&, std::span<const Move>, int at, const VerifyOptions&, Verification&,
                      Alternative*, TiedMoves* shared = nullptr, Move resume_after = {});
    bool check_siblings(const Board&, std::span<const Move> line);
    bool resist_siblings(const Board&, std::span<const Move> line, int at, int target);
    bool resist_route(Board, std::span<const Move> line, std::span<Move> plan, int until);
    void guard_orders(const Board&, std::span<const Move> line, Move first);
    bool open_siblings(const Board&, Move main, int target);
    search::Value escape_probe(Board, Side, int nodes);
    bool escape_set_trial(const Board&, Move skip, int effort,
                          const search::History::Node* parent = nullptr);
    bool escape_after_capture(const Board&);
    Move pawn_escape(const Board&, bool test_return, const search::History::Node* parent = nullptr);
    bool refute_after_flight(const Board&);
    bool force_check(const Board&, std::span<const Move> line, int at, int value);
    bool before_rook_loss(const Board&, Move main, int value);
    bool before_exchange(const Board&, std::span<const Move> line, int value);
    bool recapture_escape(const Board&, int captured, bool nested = false);
    bool verify_line(Board, std::span<const Move>, const VerifyOptions&, Verification&,
                     Alternative* = nullptr, int trial_before = 0, bool fixed_first = false,
                     int checked_prefix = 0);
    bool verify_recorded(const Board&, std::span<const Move>, const VerifyOptions&, Verification&,
                         Alternative* = nullptr, bool fixed_first = false);
    bool find_line(Board, std::vector<Move>, const VerifyOptions&, Verification&, Alternative*,
                   int fixed, int checked_prefix);

    void assess(const Board&, Side, const Options&, Analysis&);
    void limited_line(Board, Side, int limit, Cursor, Analysis&, std::vector<int> upper = {});
    struct Shortcuts;
    struct Limited;
    void reduce_strategy(const Board&, Side, int limit, const Cursor&, Analysis&);
    int refine_path(Board, Side, Result, std::vector<int>, int, int, std::vector<Move>*,
                    int ceiling = search::Infinity);
    bool discount_extension(Board end, std::span<const Move>, int begin, int offset, bool verified);
    bool alternative_extension(const Board&, Side, Analysis&);
    void historical(const Board&, Side, int limit, const Cursor&, Analysis&, bool refresh = false);
    void explain_history(Board, Side, Analysis&);
};
}  // namespace tsume
