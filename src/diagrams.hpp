#pragma once

#include "board.hpp"
#include <array>
#include <memory>
#include <vector>

namespace tsume::search {

// Exact positions for the closed set in a disproof. In a legal tsume
// tree the defending king is in check exactly on the defender's turn,
// so the turn is implicit. No hash match by itself may close a branch.
struct Diagram {
    std::array<Key,4> words;
    bool operator==(const Diagram&) const = default;

    static Diagram pack(const Board& b) {
        // Low bit first. Both king squares (including an absent attacking
        // king) fit in 13 bits. Mark their squares empty in the bitmap.
        // Each square uses one bit plus 3/5/7 bits for a pawn/minor/major.
        // A man in hand needs at most the same extra bits. Thus even a
        // full set occupies at most 13 + 81 + 18*3 + 16*5 + 4*7 = 256.
        struct Code { unsigned bits, extra; };
        static constexpr auto codes = [] {
            std::array<Code,32> codes{};
            for (unsigned p=0; p<32; ++p) {
                unsigned flags = p>>3; // promotion and side
                switch (raw(p)) {
                case Pawn:   codes[p] = { 1u | (flags<<2),3}; break;
                case Lance:  codes[p] = { 3u | (flags<<4),5}; break;
                case Knight: codes[p] = {11u | (flags<<4),5}; break;
                case Silver: codes[p] = { 7u | (flags<<4),5}; break;
                case Gold:   codes[p] = {15u | ((p>>4)<<5),5}; break;
                case Bishop: codes[p] = {31u | (flags<<6),7}; break;
                case Rook:   codes[p] = {63u | (flags<<6),7}; break;
                }
            }
            return codes;
        }();
        Key data[5]{Key(81*b.king[Attack]+b.king[Defend])};
        auto append = [&](unsigned offset, unsigned code) {
            unsigned slot = offset/64, shift = offset%64;
            data[slot] |= Key(code)<<shift;
            if (shift>56) data[slot+1] |= code>>(64-shift);
        };
        unsigned offset = 13;
        Bits men = b.occupied & ~bit(b.king[Attack]) & ~bit(b.king[Defend]);
        while (men) {
            int sq = pop(men);
            auto code = codes[b.cell[sq]];
            append(offset+sq,code.bits);
            offset += code.extra;
        }
        offset += 81;
        // Prefix codes 1s, 01pps, 001ps. Trailing zeros cannot start
        // another complete code. Missing pieces need no placeholder.
        for (Side s : {Attack,Defend}) {
            if (!b.hand[s]) continue;
            for (unsigned p=Pawn; p<=Rook; ++p) {
                int n = number(b.hand[s],p);
                if (!n) continue;
                unsigned code = p==Pawn ? 1 | (s<<1) :
                                p<Bishop ? 2 | ((p-Lance)<<2) | (s<<4) :
                                           4 | ((p-Bishop)<<3) | (s<<4);
                while (n--) {
                    append(offset,code);
                    offset += p==Pawn ? 2 : 5;
                }
            }
        }
        assert(offset<=256);
        return {{data[0],data[1],data[2],data[3]}};
    }

    unsigned index(unsigned mask) const {
        Key x = (words[0] ^ std::rotl(words[1],17)) * 0x9e3779b97f4a7c15ULL;
        Key y = (words[2] ^ std::rotl(words[3],31)) * 0x94d049bb133111ebULL;
        x ^= std::rotl(y,23);
        return unsigned((x^(x>>32))*0xbf58476d1ce4e5b9ULL >> 32) & mask;
    }
};

// Fixed-size pages avoid keeping two large copies during vector growth.
// Store links separately to avoid padding a diagram out to 40 bytes.
class Diagrams {
    static constexpr unsigned PageSize = 2048, MaxHeads = 1u<<20;
    struct Page {
        Diagram pos[PageSize];
        unsigned prev[PageSize];
    };
    std::vector<std::unique_ptr<Page>> pages;
    std::vector<unsigned> top = std::vector<unsigned>(4096);
    unsigned size = 0;
    const unsigned limit;
    std::uint64_t inserted = 0;

    void link(unsigned i) {
        auto& page = *pages[i/PageSize];
        unsigned j = i%PageSize;
        auto& head = top[page.pos[j].index(unsigned(top.size()-1))];
        page.prev[j] = head;
        head = i+1;
    }
    void unlink(unsigned i) {
        auto& page = *pages[i/PageSize];
        unsigned j = i%PageSize;
        auto* p = &top[page.pos[j].index(unsigned(top.size()-1))];
        while (*p!=i+1) {
            assert(*p);
            unsigned k = *p-1;
            p = &pages[k/PageSize]->prev[k%PageSize];
        }
        *p = page.prev[j];
    }
public:
    static constexpr unsigned Limit = 1u<<22;
    explicit Diagrams(unsigned capacity = Limit) : limit(capacity) {
        assert(limit && limit<=Limit);
    }
    enum Result { Present, Added, Full };
    std::uint64_t count() const { return inserted; }
    Result insert(const Board& b, unsigned* earlier = nullptr, bool rolling = false) {
        auto d = Diagram::pack(b);
        for (unsigned id=top[d.index(unsigned(top.size()-1))]; id;) {
            auto& page = *pages[(id-1)/PageSize];
            unsigned j = (id-1)%PageSize;
            if (d==page.pos[j]) {
                if (earlier) *earlier = id;
                return Present;
            }
            id = page.prev[j];
        }
        if (size==limit) {
            if (!rolling) return Full;
            unsigned i = unsigned(inserted%limit);
            unlink(i);
            pages[i/PageSize]->pos[i%PageSize] = d;
            link(i);
            ++inserted;
            return Added;
        }
        if (size==2*top.size() && top.size()<MaxHeads) {
            top.assign(top.size()*16,0);
            for (unsigned i=0; i<size; ++i) link(i);
        }
        if (!(size%PageSize)) pages.push_back(std::make_unique_for_overwrite<Page>());
        pages.back()->pos[size%PageSize] = d;
        link(size++);
        ++inserted;
        return Added;
    }
};

} // namespace tsume::search
