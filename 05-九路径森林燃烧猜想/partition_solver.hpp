#ifndef NINE_PATHS_PARTITION_SOLVER_HPP
#define NINE_PATHS_PARTITION_SOLVER_HPP

#include <algorithm>
#include <cstdint>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace partition_solver {

inline constexpr int unavailable = 1000;

// The largest t of the first m odd numbers add up to t(2m-t).
inline int minimum_sources(int length, int rounds) {
    for (int t = (length % 2 ? 1 : 2); t <= rounds; t += 2) {
        if (length <= t * (2 * rounds - t)) return t;
    }
    return unavailable;
}

namespace detail {
using Mask = std::uint64_t;

inline Mask bit(int index) { return Mask{1} << index; }
inline int largest(Mask mask) { return 63 - __builtin_clzll(mask); }
inline int smallest(Mask mask) { return __builtin_ctzll(mask); }
inline int odd(int index) { return 2 * index + 1; }

// Lower bound for an arbitrary mask of still-unused capacities.
inline int minimum_in_mask(int target, Mask mask) {
    int sum = 0;
    int used = 0;
    while (mask) {
        const int index = largest(mask);
        mask ^= bit(index);
        sum += odd(index);
        ++used;
        if (sum >= target && used % 2 == target % 2) return used;
    }
    return unavailable;
}

class Search {
public:
    std::vector<Mask> witness;

    bool solve(Mask mask, const std::vector<int>& lengths) {
        // Sum of unused capacities equals sum of the remaining target lengths.
        if (lengths.size() == 1) {
            witness.push_back(mask);
            return true;
        }
        int sum_of_bounds = 0;
        int best_bound = unavailable;
        std::size_t selected = 0;
        for (std::size_t i = 0; i < lengths.size(); ++i) {
            const int bound = minimum_in_mask(lengths[i], mask);
            sum_of_bounds += bound;
            if (bound < best_bound) {
                best_bound = bound;
                selected = i;
            }
        }
        const int slack = __builtin_popcountll(mask) - sum_of_bounds;
        if (slack < 0) return false;
        const int target = lengths[selected];
        std::vector<int> rest = lengths;
        rest.erase(rest.begin() + selected);
        for (int k = best_bound; k <= best_bound + slack; k += 2) {
            if (choose(mask, 0, k, target, mask, rest)) return true;
        }
        return false;
    }

private:
    bool choose(Mask available, Mask chosen, int k, int target, Mask original,
                const std::vector<int>& rest) {
        if (k == 0) {
            if (target != 0 || !solve(original ^ chosen, rest)) return false;
            witness.push_back(chosen);
            return true;
        }
        if (target <= 0 || __builtin_popcountll(available) < k || target % 2 != k % 2)
            return false;

        int low = 0, high = 0;
        Mask lower_bits = available, upper_bits = available;
        for (int i = 0; i < k; ++i) {
            low += odd(smallest(lower_bits));
            lower_bits &= lower_bits - 1;
            const int index = largest(upper_bits);
            high += odd(index);
            upper_bits ^= bit(index);
        }
        if (target < low || target > high) return false;

        // Descending choice enumerates each k-subset only once.
        while (available) {
            const int index = largest(available);
            const Mask b = bit(index);
            available ^= b;
            if (odd(index) <= target &&
                choose(available, chosen | b, k - 1, target - odd(index), original, rest))
                return true;
            if (__builtin_popcountll(available) < k) break;
        }
        return false;
    }
};
} // namespace detail

// Return true only after replaying the complete partition found by the search.
// A malformed search witness is a verifier error, distinct from an unsolved target.
inline std::optional<std::vector<std::uint64_t>> checked_partition(
    int rounds, const std::vector<int>& sorted_lengths) {
    const auto& lengths = sorted_lengths;
    if (rounds < 1 || rounds > 63 || lengths.empty() ||
        !std::is_sorted(lengths.begin(), lengths.end()) ||
        std::any_of(lengths.begin(), lengths.end(), [](int x) { return x <= 0; }) ||
        std::accumulate(lengths.begin(), lengths.end(), 0LL) != rounds * rounds)
        return std::nullopt;
    const detail::Mask full = detail::bit(rounds) - 1;
    detail::Search search;
    if (!search.solve(full, lengths)) return std::nullopt;
    detail::Mask used = 0;
    std::vector<std::pair<int, detail::Mask>> groups;
    for (detail::Mask group : search.witness) {
        if (!group || (used & group) || (group & ~full))
            throw std::logic_error("invalid or overlapping witness mask");
        used |= group;
        int sum = 0;
        for (auto bits = group; bits; bits &= bits - 1) {
            sum += detail::odd(detail::smallest(bits));
        }
        groups.emplace_back(sum, group);
    }
    std::sort(groups.begin(), groups.end());
    if (used != full || groups.size() != lengths.size())
        throw std::logic_error("witness does not realize the required partition");
    std::vector<detail::Mask> masks;
    for (std::size_t i = 0; i < groups.size(); ++i) {
        if (groups[i].first != lengths[i])
            throw std::logic_error("witness does not realize the required partition");
        masks.push_back(groups[i].second);
    }
    return masks;
}

inline bool has_checked_partition(int rounds, const std::vector<int>& lengths) {
    if (std::is_sorted(lengths.begin(), lengths.end()))
        return checked_partition(rounds, lengths).has_value();
    auto sorted = lengths;
    std::sort(sorted.begin(), sorted.end());
    return checked_partition(rounds, sorted).has_value();
}
} // namespace partition_solver
#endif
