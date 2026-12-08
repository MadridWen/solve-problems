#include "partition_solver.hpp"
#include <array>
#include <iostream>
#include <string>

namespace {
constexpr int path_count = 9;
constexpr int minimum_length = 68;
constexpr int infeasible = -10000;
using Count = std::uint64_t;

class ExtensionCheck {
    const int rounds, target_sum, maximum;
    const bool export_children;
    std::vector<int> costs;
    std::vector<int> bounds;
    std::array<int, path_count> parent{};
    Count parents = 0, certified = 0, blocked = 0;

    int& bound(int x, int k, int sum) {
        return bounds[(x * (path_count + 1) + k) * (target_sum + 1) + sum];
    }

    void prepare_bounds() {
        // Maximum total B for k lengths >= x with a prescribed sum.
        // Partition the multisets by whether they contain x.
        bound(maximum + 1, 0, 0) = 0;
        for (int x = maximum; x >= minimum_length; --x) {
            costs[x] = partition_solver::minimum_sources(x, rounds);
            for (int k = 0; k <= path_count; ++k) {
                for (int sum = 0; sum <= target_sum; ++sum) {
                    int best = bound(x + 1, k, sum);
                    if (k && sum >= x) {
                        const int previous = bound(x, k - 1, sum - x);
                        if (previous != infeasible)
                            best = std::max(best, costs[x] + previous);
                    }
                    bound(x, k, sum) = best;
                }
            }
        }
    }

    void check_children() {
        ++parents;
        for (int i = 0; i < path_count; ++i) {
            if (i && parent[i] == parent[i - 1]) continue;
            std::vector<int> child(parent.begin(), parent.end());
            child[i] += 2 * rounds + 1;
            std::sort(child.begin(), child.end());
            int need = 0;
            for (int x : child) need += partition_solver::minimum_sources(x, rounds + 1);
            if (need > rounds + 1) {
                ++blocked;
                continue;
            }
            if (!partition_solver::has_checked_partition(rounds + 1, child)) {
                std::cerr << "Uncertified child at m=" << rounds + 1 << ':';
                for (int length : child) std::cerr << ' ' << length;
                std::cerr << '\n';
                throw std::runtime_error("extension has no partition");
            }
            if (export_children) {
                std::cout << rounds + 1;
                for (int length : child) std::cout << ' ' << length;
                std::cout << '\n';
            }
            ++certified;
        }
    }

    void enumerate(int first, int left, int remaining, int prefix_cost) {
        const int best = bound(first, left, remaining);
        if (best == infeasible || best + prefix_cost <= rounds) return;
        if (left == 0) {
            check_children();
            return;
        }
        for (int x = first; x <= remaining / left; ++x) {
            parent[path_count - left] = x;
            enumerate(x, left - 1, remaining - x, prefix_cost + costs[x]);
        }
    }

public:
    explicit ExtensionCheck(int m, bool export_children)
        : rounds(m), target_sum(m * m), maximum(target_sum - (path_count - 1) * minimum_length),
          export_children(export_children),
          costs(maximum + 1),
          bounds((maximum + 2) * (path_count + 1) * (target_sum + 1), infeasible) {}

    void run() {
        prepare_bounds();
        enumerate(minimum_length, path_count, target_sum, 0);
        if (!export_children)
            std::cout << rounds << ' ' << parents << ' ' << certified << ' ' << blocked << '\n';
    }
};
}

int main(int argc, char** argv) {
    try {
        const bool export_children = argc == 3 && std::string(argv[1]) == "--children";
        if (argc != 1 && argc != 3)
            throw std::invalid_argument("usage: verify_extensions [first last | --children parent_round]");
        const int start = argc == 3 ? std::stoi(argv[export_children ? 2 : 1]) : 25;
        const int end = argc == 3 ? std::stoi(argv[2]) : 36;
        if (start < 25 || end > 36 || start > end)
            throw std::invalid_argument("require 25 <= first <= last <= 36");
        for (int m = start; m <= end; ++m) ExtensionCheck(m, export_children).run();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
