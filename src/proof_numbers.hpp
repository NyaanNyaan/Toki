#pragma once

#include "transposition.hpp"
#include <cmath>

namespace tsume::search {
template<PN Divisor>
constexpr PN contribution(PN x) { return (x+Divisor-1)/Divisor; }

// Holding every other child fixed, invert
//     max(x_i) + sum_{i != argmax} ceil(x_i / Divisor).
// Raising a non-maximum does not raise the maximum until it catches up.
template<PN Divisor>
constexpr PN sum_bound(PN bound, PN total, PN largest, PN current) {
    if (bound==Inf) return Inf;
    const PN gap = bound-total;
    const PN base = contribution<Divisor>(current);
    const PN spare = contribution<Divisor>(largest)-base;
    if (gap<=spare) return (base+gap-1)*Divisor+1;
    return largest+(gap-spare);
}

// At an OR node p is the child's proof number and d is its disproof
// number. At an AND node swap the two. Estimate marginal work as
// d times d/(d+scale*p). Retain the largest residual, so a single
// child costs its full d. Apply only to open children.
template<Side S>
constexpr PN smooth_cost(PN d, PN p) {
    constexpr PN width = S==Attack ? 2 : 1;
    constexpr PN scale = S==Attack ? 3 : 1;
    if (!d) return 0;
    const auto denominator = width*(d+std::uint64_t(p)*scale);
    return PN((std::uint64_t(d)*d-1)/denominator+1);
}

// The cost and its residual are nondecreasing when d increases.
// The cost reaches 'quota' whenever d*d > t*(d+r). The full
// residual gives the other limit. Check the rounded root in integers.
template<Side S>
inline PN smooth_bound(PN bound, PN total, PN residual, PN d, PN p) {
    if (bound==Inf) return Inf;
    constexpr PN width = S==Attack ? 2 : 1;
    constexpr PN scale = S==Attack ? 3 : 1;
    const PN quota = bound-total+smooth_cost<S>(d,p);
    const PN cap = residual+quota;
    const auto r = std::uint64_t(p)*scale;
    const auto t = std::uint64_t(quota-1)*width;
    auto meets = [&](PN x) {return std::uint64_t(x)*x>t*(x+r);};
    if (t>=cap || !meets(cap)) return cap;
    PN x = PN((t+std::sqrt(double(t)*(t+4.*r)))*.5)+1;
    if (meets(x-1)) --x;
    if (!meets(x)) ++x;
    return std::min(cap,x);
}

// A second estimate of marginal work. The first p units of d have
// a constant discount, the units above p count four times as much.
template<Side S>
constexpr PN linear_cost(PN d, PN p) {
    constexpr PN width = S==Attack ? 8 : 4;
    static_assert(4ULL*Inf+width<=UINT32_MAX);
    const PN units = d+3*(d-std::min(d,p));
    return (units+width-1)/width;
}

// Invert max(residual_i) + sum(linear_i), varying only the selected d.
// Either the partial contribution reaches 'quota' or its residual sets
// a new maximum. Both are nondecreasing for a fixed p.
template<Side S>
constexpr PN linear_bound(PN bound, PN total, PN residual, PN d, PN p) {
    if (bound==Inf) return Inf;
    constexpr PN width = S==Attack ? 8 : 4;
    const PN quota = bound-total+linear_cost<S>(d,p);
    const std::uint64_t limit = std::uint64_t(quota-1)*width;
    const auto need = limit<p ? limit+1 : p+(limit-p)/4+1;
    return PN(std::min<std::uint64_t>(residual+quota,need));
}

}  // namespace tsume::search
