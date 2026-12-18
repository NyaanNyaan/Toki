#pragma once

#include "board.hpp"
#include <iterator>
#include <vector>

namespace tsume::search {
namespace order {

// Both inputs start on the attack. The caller establishes legality,
// optimality and the common endpoint, including the actual reserves.
inline int token(Move move, int ply) { return move.code | ((ply&1)<<16); }

struct Transfer {
    int block, take;
    Move replay;
};

// Track a dropped interposition on its square. The checking sequence
// may include other moves before the capture. Moving the block away
// breaks the link. Spend the captured piece at most once.
inline std::vector<Transfer> transfers(std::span<const Move> moves) {
    int blocked[81]{};
    std::vector<Transfer> held[King];
    std::vector<Transfer> result;
    for (int i=0; i<int(moves.size()); ++i) {
        Move m = moves[i];
        if (!m.is_drop()) blocked[m.from()] = 0;
        int& at = blocked[m.to()];
        if (i&1) {
            at = m.is_drop() ? i : 0;
            continue;
        }
        if (at && m.capture==moves[at].before)
            held[m.capture].push_back({token(moves[at],at),m.code,{}});
        at = 0;
        if (m.is_drop() && !held[m.before].empty()) {
            auto& pieces = held[m.before];
            result.push_back(pieces.back());
            result.back().replay = m;
            pieces.pop_back();
        }
    }
    return result;
}

inline std::vector<int> sorted(std::span<const Move> moves) {
    std::vector<int> keys;
    keys.reserve(moves.size());
    for (int i=0; i<int(moves.size()); ++i) keys.push_back(token(moves[i],i));
    std::sort(keys.begin(),keys.end());
    return keys;
}

// If the checks are exchanged, a newly captured piece can become
// available to block a ray. Allow the change of kind only as a pair
// of drops, one by each side, with the same capture in between.
inline bool permutation(std::span<const Move> line, std::span<const Move> alt) {
    if (line.size()!=alt.size()) return false;
    auto a = sorted(line), b = sorted(alt);
    if (a==b) return true;
    std::vector<int> left, right;
    std::set_difference(a.begin(),a.end(),b.begin(),b.end(),std::back_inserter(left));
    if (left.size()%2) return false;
    std::set_difference(b.begin(),b.end(),a.begin(),a.end(),std::back_inserter(right));
    auto other = transfers(alt);
    auto present = [](auto& keys, int key) {
        return std::find(keys.begin(),keys.end(),key)!=keys.end();
    };
    auto consume = [](auto& keys, int key) {
        keys.erase(std::find(keys.begin(),keys.end(),key));
    };
    for (auto x : transfers(line)) {
        if (!present(left,x.block) || !present(left,x.replay.code)) continue;
        for (auto& y : other) {
            if (x.take!=y.take || !present(right,y.block) || !present(right,y.replay.code)) continue;
            // The capture fixes the block's square. The second drop
            // must also have the same destination in the two orders.
            if (x.replay.to()!=y.replay.to()) continue;
            consume(left,x.block);
            consume(left,x.replay.code);
            consume(right,y.block);
            consume(right,y.replay.code);
            y = {};
            if (left.empty()) return true;
            break;
        }
    }
    return false;
}
}  // namespace order
}  // namespace tsume::search
