#pragma once

#include "solver.hpp"
#include <cstdlib>
#include <cstring>
#ifdef __linux__
#include <sys/mman.h>
#endif
#if defined(__AVX2__) || defined(__BMI2__)
#include <immintrin.h>
#endif

namespace tsume::search {
using PN = std::uint32_t;
constexpr PN Inf = 1'000'000'000;
// Estimates are specific to both hands. Spread them out without
// scattering wins and losses, which also apply to other hands.
constexpr Key estimate_key(Key key, Hand hand) {
    const Key h = Key(hand)*0x9e3779b97f4a7c15ULL;
    return key^h^(h>>32);
}

constexpr std::uint16_t NoRep = 65535;
// For a win, hand is the minimum attacking material needed for the proof.
// For a loss, it is the maximum attacking material covered by the refutation.
// lo..hi track the stack frames on which a conditional refutation depends.
// In a private prefix table, hi=1 fixes the exact hand when any position
// in the proof has a board in the prefix, including the terminal board.
struct Value {
    PN pn, dn;
    Hand hand;
    std::uint16_t len, best, lo, hi;

    static Value win(Hand h, unsigned len = 0, std::uint16_t m = 0) {
        return {0,Inf,h,std::uint16_t(std::min(len,65534u)),m,NoRep,0};
    }
    static Value lose(Hand h) { return {Inf,0,h,0,0,NoRep,0}; }
    static Value estimate(PN pn, PN dn, Hand h) { return {pn,dn,h,0,0,NoRep,0}; }
    bool mate() const { return pn == 0; }
    bool nomate() const { return dn == 0; }
    bool solved() const { return !pn || !dn; }
    bool conditional() const { return lo != NoRep; }
    // In df-pn the only disproof flag allowed in the ordinary table
    // is a forbidden prefix or check. Window scores use a separate table.
    bool independent_loss() const { return nomate() && !len && !conditional(); }
    void depend(const Value& v) {
        lo = std::min(lo,v.lo);
        hi = std::max(hi,v.hi);
    }
    void discharge(int ply) {
        if (lo >= ply) { lo = NoRep; hi = 0; }
        else if (hi >= ply) hi = std::uint16_t(ply - 1);
    }
};

// A bucket fits in one 64-byte cache line. The bucket index already
// supplies the low 13 bits of the board key, even for a 1 MiB split hash.
// Retain every remaining bit. All proof data (including hands, repetition
// conditions, legal length and move) round-trips exactly. Only provisional
// search priorities and the replacement weight can be rounded.
struct Slot {
    Key tag, data;
    static constexpr Key IndexBits = 8191;
    static constexpr Hand HandMask = (1u<<27)-1;
    // The gaps separating the counts in a hand are never set. In an
    // open entry they hold six bits of ordering information at no cost
    // to key precision, table capacity or the proof/disproof numbers.
    static constexpr Hand Gaps = Guard & HandMask;
    static constexpr Hand Exact = 1u<<5;
    static_assert((Exact&Gaps)==Exact);
    static Hand pack_hint(unsigned hint) {
#ifdef __BMI2__
        return _pdep_u32(hint,Gaps);
#else
        Hand bits = 0;
        for (auto g=Gaps; g; g&=g-1, hint>>=1)
            if (hint&1) bits |= g&-g;
        return bits;
#endif
    }
    static unsigned unpack_hint(Hand bits) {
#ifdef __BMI2__
        return _pext_u32(bits,Gaps);
#else
        unsigned hint = 0, bit = 1;
        for (auto g=Gaps; g; g&=g-1, bit<<=1)
            if (bits & (g&-g)) hint |= bit;
        return hint;
#endif
    }
    enum Type { Open, Win, Loss, Conditional };
    bool empty() const { return !tag; }
    Type type() const { return Type(tag&3); }
    bool matches(Key key) const { return ((tag^key) & ~IndexBits)==0; }
    Key key_with_index(Key index) const { return (tag & ~IndexBits) | (index & IndexBits); }
    int highest() const { return int((data>>44)&4095); }
    std::uint32_t anchor() const { return std::uint32_t(data); }
    std::uint16_t length() const { return std::uint16_t(data>>43); }

    // For open nodes keep small proof numbers exact. Larger positive
    // estimates keep their highest seven bits and never become zero.
    static PN encode(PN n) {
        if (n<2048) return n;
        int e = std::bit_width(n)-12;
        return 2048+(e<<6)+((n>>(5+e))&63);
    }
    static PN decode(PN n) {
        return n<2048 ? n : (64+(n&63)) << (5+((n-2048)>>6));
    }
    // A conditional refutation uses the two 12-bit ply indices and the
    // complete 32-bit ancestor id. Its hand fits in 17 bits using the
    // actual inventory limits (19 * 5^4 * 3^2 possible hands).
    static unsigned encode_hand(Hand h) {
        unsigned n = 0;
        for (int p=Rook; p>=Pawn; --p) n = n*(stock[p]+1)+number(h,p);
        return n;
    }
    Hand hand() const {
        if (type()!=Conditional) return Hand(data)&(HandMask&~Guard);
        unsigned n = (unsigned(tag&IndexBits)>>2) | ((unsigned(data>>56)&63)<<11);
        Hand h = 0;
        for (int p=Pawn; p<=Rook; ++p) {
            h += unit(p)*(n%(stock[p]+1));
            n /= stock[p]+1;
        }
        return h;
    }
    unsigned priority() const {
        assert(type()!=Conditional);
        auto w = unsigned(tag&IndexBits)>>2;
        if (type()==Open) {
            w &= 255;
            return w<128 ? w : (16+(w&15)) << (3+((w-128)>>4));
        }
        return (w | (unsigned(data>>59)<<11)) + 64u;
    }
    Value read() const {
        Hand h = hand();
        auto best = std::uint16_t(data>>27);
        if (type()==Win) {
            auto v = Value::win(h,length(),best);
            v.hi = (data&Exact) != 0;
            return v;
        }
        if (type()==Open) {
            PN p = decode(unsigned(data>>43)&4095);
            PN d = decode(unsigned(data>>55) | (unsigned(tag&IndexBits)>>10<<9));
            Value v = Value::estimate(p,d,h);
            v.best = best;
            v.len = unpack_hint(Hand(data));
            return v;
        }
        Value v = Value::lose(h);
        if (type()==Loss) {
            v.best = best;
            v.len = length();
        } else {
            // No move is needed for a refutation conditional on this stack.
            v.lo = (data>>32)&4095;
            v.hi = highest();
            v.len = (data>>62)&1;
        }
        return v;
    }
    static Slot make(Key key, const Value& v, unsigned weight) {
        assert(weight && !(v.hand & (~HandMask|Guard)));
        assert(!v.nomate() || v.len<=1);
        Key tag = key & ~IndexBits;
        if (v.conditional()) {
            assert(v.nomate() && v.lo<=v.hi && v.hi<MaxPly);
            unsigned h = encode_hand(v.hand);
            return {tag | Conditional | ((h&2047)<<2),
                    weight | (Key(v.lo)<<32) | (Key(v.hi)<<44) | (Key(h>>11)<<56) | (Key(v.len)<<62)};
        }
        Key data = v.hand | (Key(v.best)<<27);
        if (v.solved()) {
            weight = std::min(65535u,weight);
            if (v.mate() && v.hi) data |= Exact;
            return {tag | (v.mate()?Win:Loss) | ((weight&2047)<<2),
                    data | (Key(v.len)<<43) | (Key(weight>>11)<<59)};
        }
        // Replacement effort uses a byte. Small subtrees keep their full
        // weight. For larger ones use 16 levels per doubling up to 31744.
        if (weight>=128) {
            unsigned e = std::bit_width(weight)-8;
            weight = std::min(255u,128+(e<<4)+((weight>>(e+3))&15));
        }
        auto dn = encode(v.dn);
        assert(v.len<64);
        data |= pack_hint(v.len);
        return {tag | (weight<<2) | ((dn>>9)<<10), data | (Key(encode(v.pn))<<43) | (Key(dn)<<55)};
    }
};
static_assert(MaxPly<=4096);
static_assert(sizeof(Slot)==16);

struct Bucket {
    Key tags[4], data[4];
    Slot read(unsigned i) const { return {tags[i],data[i]}; }
    void put(unsigned i, Slot slot) {
        tags[i] = slot.tag;
        data[i] = slot.data;
    }
    unsigned matches(Key key) const {
#ifdef __AVX2__
        auto t = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(tags));
        auto hi = _mm256_and_si256(t,_mm256_set1_epi64x(~Slot::IndexBits));
        auto eq = _mm256_cmpeq_epi64(hi,_mm256_set1_epi64x(key & ~Slot::IndexBits));
        return _mm256_movemask_pd(_mm256_castsi256_pd(eq));
#else
        unsigned bits = 0;
        for (int i=0; i<4; ++i) bits |= unsigned(read(i).matches(key))<<i;
        return bits;
#endif
    }
};
static_assert(sizeof(Bucket)==64);

constexpr Key SideKey = 0x355ebaea97d26d3dULL;
constexpr Key position_key(Key key, Side s) { return s == Attack ? key : key ^ SideKey; }

// Start with a small working set. On a split a bucket's entries either
// stay put or migrate into its previously unused twin. No second hash table
// is allocated, even for a search which fills the whole memory budget.
struct Table {
    Bucket* buckets = nullptr;
    std::size_t capacity, maximum, mask = 0, used = 0;
    static constexpr std::size_t Initial = (8u<<20)/sizeof(Bucket);
    std::size_t initial_mask = 0;
    // Negative lookup filter for the first 8 MiB. The 13 low bits
    // choose a word, the 6 high bits a bit. Neither changes during
    // a split. Evictions may leave false positives until reset.
    alignas(64) std::uint64_t present[Slot::IndexBits+1];
    bool possible(Key key) const {
        return mask>=Initial || ((present[key & Slot::IndexBits] >> (key>>58)) & 1);
    }
    explicit Table(int mb) {
        if (mb < 1 || mb > MaxHashMiB) throw std::invalid_argument("hash must be 1..2048 MiB");
        maximum = capacity = std::bit_floor(std::size_t(mb)*1024*1024 / sizeof(Bucket));
    }
    ~Table() { release(); }
    Table(const Table&) = delete;
    Table& operator=(const Table&) = delete;
    void release() {
#ifdef __linux__
        if (buckets) munmap(buckets,capacity*sizeof(Bucket));
#else
        std::free(buckets);
#endif
        buckets = nullptr;
    }
    void reset(bool split = false, bool small = false) {
        reset_to(split ? maximum/2 : maximum,small);
    }
    void reset_to(std::size_t target, bool small = false) {
        assert(std::has_single_bit(target) && target<=maximum && target>Slot::IndexBits);
        // Reuse the pages but no entries. Only [0,mask] could have been
        // written as the active table doubles monotonically during search.
        bool reuse = buckets && target==capacity && mask<Initial;
        if (reuse) {
            std::memset(buckets,0,(mask+1)*sizeof(Bucket));
        } else {
            release();
            capacity = target;
            allocate();
        }
        assert(capacity>Slot::IndexBits);
        std::memset(present,0,sizeof(present));
        mask = Slot::IndexBits;
        initial_mask = small ? mask : std::min(capacity,Initial)-1;
        used = 0;
    }
    void allocate() {
#ifdef __linux__
        auto bytes = capacity*sizeof(Bucket);
        void* mem = mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
        if (mem == MAP_FAILED) throw std::bad_alloc();
        madvise(mem,bytes,MADV_HUGEPAGE);
        buckets = static_cast<Bucket*>(mem);
#else
        buckets = static_cast<Bucket*>(std::calloc(capacity,sizeof(Bucket)));
        if (!buckets) throw std::bad_alloc();
#endif
    }
    // Start in 512 KiB so a tiny query does not fault in, or have to
    // clear, a whole 8 MiB window. Spread the entries before the first
    // possible eviction. Only the low 13 bits are absent from a tag,
    // so we can jump directly to the regular size without probing or
    // re-encoding any entries. Preserve their order within each bucket.
    void expand() {
        assert(mask>=Slot::IndexBits && mask<initial_mask);
#if defined(__linux__) && defined(MADV_POPULATE_WRITE)
        // Child probes read many empty buckets before their first write.
        // Avoid a separate copy-on-write fault per page. Older kernels
        // can ignore or reject this hint without affecting correctness.
        madvise(buckets,(initial_mask+1)*sizeof(Bucket),MADV_POPULATE_WRITE);
#endif
        for (std::size_t i=0; i<=mask; ++i) {
            auto& b = buckets[i];
            if (!b.tags[0]) continue;
            int keep = 0;
            for (int j=0; j<4; ++j) {
                Slot e = b.read(j);
                if (e.empty()) break;
                auto offset = e.tag & (initial_mask ^ mask);
                if (!offset) b.put(keep++,e);
                else {
                    auto& dst = buckets[i+offset];
                    int k = 0;
                    // Only earlier slots in b can have this destination.
                    while (k<j && dst.tags[k]) ++k;
                    assert(!dst.tags[k]);
                    dst.put(k,e);
                }
            }
            while (keep<4 && b.tags[keep]) b.tags[keep++] = 0;
        }
        mask = initial_mask;
    }
    Bucket& writable(Key key) {
        if (mask<Initial) present[key & Slot::IndexBits] |= std::uint64_t(1)<<(key>>58);
        if (mask<initial_mask && (used>=512 || get(key).tags[3])) [[unlikely]] expand();
        return buckets[key & mask];
    }
    void grow() {
        auto n = mask+1;
        if (n >= capacity) return;
        for (std::size_t i = 0; i < n; ++i) {
            int low = 0, high = 0;
            for (int j=0; j<4; ++j) {
                auto e = buckets[i].read(j);
                if (e.empty()) break;
                if (e.tag & n) buckets[i+n].put(high++,e);
                else buckets[i].put(low++,e);
            }
            while (low<4) buckets[i].tags[low++] = 0;
        }
        mask = n*2-1;
    }
    // Only conditional losses refer to the current numbering of path
    // nodes. Compact each affected bucket so lookups may still stop at
    // the first empty slot. Retain proofs and ordinary search estimates.
    void discard_conditional() {
        for (std::size_t i = 0; i <= mask; ++i) {
            Bucket& b = buckets[i];
            int keep = 0;
            for (int j = 0; j < 4; ++j) {
                auto entry = b.read(j);
                if (entry.empty()) break;
                if (entry.type()==Slot::Conditional) {
                    --used;
                    continue;
                }
                if (keep!=j) b.put(keep,entry);
                ++keep;
            }
            while (keep<4 && b.tags[keep]) b.tags[keep++] = 0;
        }
    }
    const Bucket& get(Key key) const { return buckets[key & mask]; }
};

}  // namespace tsume::search
