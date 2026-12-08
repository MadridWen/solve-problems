// C++17. Bit i of a mask denotes the odd capacity 2*i+1.
// Usage: verify_critical ROUND [FLOOR]. The default floor is 68.
#include "partition_solver.hpp"

#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Mask = std::uint64_t;
using Count = std::uint64_t;
constexpr int path_count = 9;
constexpr int max_rounds = 36;
constexpr int max_length = 2 * max_rounds + 78 - 2;
using SubsetSums = std::bitset<max_length + 1>;

SubsetSums subset_sums(Mask mask) {
    SubsetSums sums(1);  // The empty set has sum zero.
    while (mask) {
        const int i = __builtin_ctzll(mask);
        mask &= mask - 1;
        sums |= sums << (2 * i + 1);
    }
    return sums;  // All target lengths are <= max_length; larger sums can be dropped.
}

// Visits subsets of the specified size and sum. Returning true from visit stops
// the enumeration. A skipped candidate can prevent a certificate, never create one.
template<class Visitor>
bool visit_fixed_size(Mask available, Mask chosen, int target, int size, Visitor& visit) {
    if (target <= 0 || __builtin_popcountll(available) < size)
        return false;
    if (size == 1) {
        if (target % 2 == 0 || target > 2 * (63 - __builtin_clzll(available)) + 1)
            return false;
        const Mask last = Mask{1} << (target / 2);
        return (available & last) && visit(chosen | last);
    }
    const int smallest_index = __builtin_ctzll(available);
    // The sum of size consecutive odds starting at 2*i+1 is size*(2*i+size).
    if (size * (2 * smallest_index + size) > target)
        return false;
    while (__builtin_popcountll(available) >= size) {
        const int i = 63 - __builtin_clzll(available);
        if (size * (2 * i + 2 - size) < target)
            break;
        const Mask bit = Mask{1} << i;
        available ^= bit;
        if (visit_fixed_size(available, chosen | bit, target - (2 * i + 1), size - 1, visit))
            return true;
    }
    return false;
}

class Verifier {
public:
    Verifier(int rounds, int floor)
        : rounds_(rounds), floor_(floor), upper_(2 * rounds + floor - 2),
          full_mask_((Mask{1} << rounds) - 1),
          completions_(path_count + 1, std::vector<std::vector<Count>>(
              upper_ + 2, std::vector<Count>(rounds * rounds + 1))) {
        // F(k,lo,s): leave out lo, or use one copy and permit another.
        for (int lo = floor_; lo <= upper_ + 1; ++lo)
            completions_[0][lo][0] = 1;
        for (int lo = upper_; lo >= floor_; --lo)
            for (int k = 1; k <= path_count; ++k)
                for (int s = 0; s <= rounds_ * rounds_; ++s) {
                    const Count using_lo = s < lo ? 0 : completions_[k-1][lo][s-lo];
                    completions_[k][lo][s] = completions_[k][lo+1][s] + using_lo;
                }
    }

    void run() {
        const int sum = rounds_ * rounds_;
        verify_region(full_mask_, path_count, sum, floor_);
        const Count expected = completions_[path_count][floor_][sum];
        if (covered_ != expected)
            throw std::logic_error("completion count mismatch");
        std::cout << "rounds=" << rounds_ << " floor=" << floor_
                  << " critical=" << covered_ << " obstructed=" << obstructed_
                  << " partitioned=" << covered_ - obstructed_
                  << " individually_checked=" << individual_ << '\n';
    }

    void export_region(Mask mask, int paths, int lo) {
        if ((mask & ~full_mask_) || paths < 2 || paths > path_count ||
            lo < floor_ || lo > upper_)
            throw std::invalid_argument("invalid suffix region");
        int sum = 0;
        for (Mask bits = mask; bits; bits &= bits - 1)
            sum += 2 * __builtin_ctzll(bits) + 1;
        if (!certify(mask, paths, sum, lo))
            throw std::runtime_error("suffix region was not certified");
        write_region(std::cout, mask, paths, sum, lo);
        std::cout << '\n';
    }

private:
    int rounds_, floor_, upper_;
    Mask full_mask_;
    std::vector<std::vector<std::vector<Count>>> completions_;
    std::array<std::unordered_map<Mask, bool>, path_count + 1> memo_;
    std::array<int, path_count> prefix_{};
    Count covered_ = 0, obstructed_ = 0, individual_ = 0;

    // For k sorted remaining lengths with given sum, the first must be in this interval.
    int first_min(int k, int sum, int lo) const { return std::max(lo, sum - (k-1)*upper_); }
    int first_max(int k, int sum) const { return std::min(upper_, sum/k); }

    template<class Visitor>
    bool visit_choices(Mask mask, int target, int k, Visitor visit) const {
        const int minimum_per_other_bin = (floor_ > 2*rounds_ - 1) ? 2 : 1;
        const int maximum_size = __builtin_popcountll(mask) - minimum_per_other_bin*(k-1);
        for (int size = (target % 2 ? 1 : 2); size <= maximum_size; size += 2)
            if (visit_fixed_size(mask, 0, target, size, visit))
                return true;
        return false;
    }

    struct Placement {
        Mask first_choice = 0;
        Mask covering_choice = 0;
    };

    Placement place_first(Mask mask, int k, int sum, int length) {
        Placement result;
        int attempts = 0;
        visit_choices(mask, length, k, [&](Mask choice) {
            if (!result.first_choice)
                result.first_choice = choice;
            if (certify(mask ^ choice, k-1, sum-length, length))
                result.covering_choice = choice;
            // Limiting work here only sends additional cases to the fallback.
            return result.covering_choice || ++attempts == 8;
        });
        return result;
    }

    bool cover_three(Mask mask, int a, int remainder,
                     std::vector<Mask>* certificate = nullptr) const {
        SubsetSums missing;
        for (int b = first_min(2, remainder, a); b <= first_max(2, remainder); ++b)
            missing.set(b);
        if (missing.none()) return true;
        return visit_choices(mask, a, 3, [&](Mask choice) {
            const SubsetSums covered = missing & subset_sums(mask ^ choice);
            if (certificate && covered.any())
                certificate->push_back(choice);
            missing &= ~covered;
            return missing.none();
        });
    }

    // True is a certificate for ALL legal sorted suffixes. False is inconclusive.
    // Invariant: sum equals the total capacity of mask. Therefore the cache key
    // needs only k, mask and lo. The low 8 bits suffice for lo <= 148.
    bool certify(Mask mask, int k, int sum, int lo) {
        auto& table = memo_[k];
        const Mask key = (mask << 8) | static_cast<Mask>(lo);
        if (auto it = table.find(key); it != table.end())
            return it->second;
        const bool result = certify_uncached(mask, k, sum, lo);
        if (table.size() < 1500000)
            table.emplace(key, result);
        return result;
    }

    bool certify_uncached(Mask mask, int k, int sum, int lo) {
        const int low = first_min(k, sum, lo), high = first_max(k, sum);
        if (low > high)
            return true;
        if (k == 2) {
            const SubsetSums possible = subset_sums(mask);
            for (int a = low; a <= high; ++a)
                if (!possible[a]) return false;
            return true;  // The complementary mask has sum exactly sum-a.
        }
        for (int a = low; a <= high; ++a) {
            if (k == 3) {
                if (!cover_three(mask, a, sum-a)) return false;
            } else if (!place_first(mask, k, sum, a).covering_choice) {
                return false;
            }
        }
        return true;
    }

    // Serialize successful shared regions as Lean data. Coverage is replayed
    // from the root context in Lean, including every legal prefix choice.
    void write_region(std::ostream& out, Mask mask, int k, int sum, int lo) {
        const int low = first_min(k, sum, lo), high = first_max(k, sum);
        if (low > high) {
            out << ".empty";
        } else if (k == 2) {
            out << ".two";
        } else {
            out << (k == 3 ? ".three [" : ".branch [");
            for (int a = low; a <= high; ++a) {
                if (a != low) out << ", ";
                if (k == 3) {
                    std::vector<Mask> choices;
                    if (!cover_three(mask, a, sum-a, &choices))
                        throw std::logic_error("could not replay three-path region");
                    out << '[';
                    for (std::size_t i = 0; i < choices.size(); ++i)
                        out << (i ? ", " : "") << choices[i];
                    out << ']';
                } else {
                    const Mask choice = place_first(mask, k, sum, a).covering_choice;
                    if (!choice)
                        throw std::logic_error("could not replay certified prefix");
                    out << '(' << choice << ", ";
                    write_region(out, mask ^ choice, k-1, sum-a, a);
                    out << ')';
                }
            }
            out << ']';
        }
    }

    // Here prefix_ holds a COMPLETE original forest. Its partition may differ
    // from the provisional assignments used while searching for shared proofs.
    void classify_point() {
        ++individual_;
        int need = 0;
        for (int length : prefix_)
            need += partition_solver::minimum_sources(length, rounds_);
        if (need > rounds_) {
            ++obstructed_;
        } else {
            const std::vector<int> lengths(prefix_.begin(), prefix_.end());
            if (!partition_solver::has_checked_partition(rounds_, lengths)) {
                std::cerr << "Unresolved forest at round " << rounds_ << ':';
                for (int length : lengths) std::cerr << ' ' << length;
                std::cerr << '\n';
                throw std::runtime_error("partition verification failed");
            }
        }
        ++covered_;
    }

    void classify_suffixes(int k, int sum, int lo) {
        if (k == 1) {
            if (lo <= sum && sum <= upper_) {
                prefix_.back() = sum;
                classify_point();
            }
            return;
        }
        for (int a = first_min(k, sum, lo); a <= first_max(k, sum); ++a) {
            prefix_[path_count-k] = a;
            classify_suffixes(k-1, sum-a, a);
        }
    }

    void verify_region(Mask mask, int k, int sum, int lo) {
        if (certify(mask, k, sum, lo)) {
            covered_ += completions_[k][lo][sum];
            return;
        }
        for (int a = first_min(k, sum, lo); a <= first_max(k, sum); ++a) {
            prefix_[path_count-k] = a;
            if (k == 2) {
                prefix_.back() = sum-a;
                classify_point();
                continue;
            }
            const Placement placement = place_first(mask, k, sum, a);
            if (placement.covering_choice)
                covered_ += completions_[k-1][a][sum-a];
            else if (placement.first_choice)
                verify_region(mask ^ placement.first_choice, k-1, sum-a, a);
            else
                classify_suffixes(k-1, sum-a, a);
        }
    }
};
}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 2 && argc != 3 && argc != 7)
            throw std::invalid_argument("usage: verify_critical ROUND [FLOOR [--region MASK PATHS LOWER]]");
        const int rounds = std::stoi(argv[1]);
        const int floor = argc >= 3 ? std::stoi(argv[2]) : 68;
        if (rounds < 25 || rounds > max_rounds || (floor != 68 && floor != 78))
            throw std::invalid_argument("require 25 <= ROUND <= 36 and FLOOR = 68 or 78");
        Verifier verifier(rounds, floor);
        if (argc == 7) {
            if (std::string(argv[3]) != "--region")
                throw std::invalid_argument("expected --region MASK PATHS LOWER");
            verifier.export_region(std::stoull(argv[4]), std::stoi(argv[5]), std::stoi(argv[6]));
        } else {
            verifier.run();
        }
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
