#include "partition_solver.hpp"
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <string>

namespace {
using Count = std::uint64_t;

struct Layer {
    int rounds;
    Count total = 0, impossible = 0, burnable = 0;
    std::vector<int> paths;

    void visit() {
        ++total;
        int need = 0;
        for (int x : paths) need += partition_solver::minimum_sources(x, rounds);
        if (need > rounds) {
            ++impossible;
            return;
        }
        if (!partition_solver::has_checked_partition(rounds, paths)) {
            std::cerr << "COUNTEREXAMPLE m=" << rounds << " need=" << need << ": ";
            for (int x : paths) std::cerr << x << ' ';
            std::cerr << '\n';
            std::exit(2);
        }
        ++burnable;
    }

    void enumerate(int left, int sum, int lower) {
        if (left == 1) {
            if (sum >= lower) {
                paths.push_back(sum);
                visit();
                paths.pop_back();
            }
            return;
        }
        for (int x = lower; x <= sum / left; ++x) {
            paths.push_back(x);
            enumerate(left - 1, sum - x, x);
            paths.pop_back();
        }
    }
};
}

int main(int argc, char** argv) {
    const int n = argc > 1 ? std::stoi(argv[1]) : 9;
    const int lower = argc > 2 ? std::stoi(argv[2]) : 78;
    const int start = argc > 3 ? std::stoi(argv[3]) : 27;
    const int end = argc > 4 ? std::stoi(argv[4]) : 28;
    if (n < 2 || n > 20 || lower < 1 || start < 1 || end > 40 || start > end) {
        std::cerr << "require 2 <= n <= 20, lower >= 1, 1 <= start <= end <= 40\n";
        return 1;
    }
    try {
        for (int m = start; m <= end; ++m) {
            Layer layer{m, 0, 0, 0, {}};
            const auto begin = std::chrono::steady_clock::now();
            layer.enumerate(n, m*m, lower);
            const std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - begin;
            std::cout << "n=" << n << " lower=" << lower << " m=" << m
                      << " total=" << layer.total << " impossible=" << layer.impossible
                      << " burnable=" << layer.burnable << " seconds=" << elapsed.count() << '\n';
        }
    } catch (const std::logic_error& error) {
        std::cerr << error.what() << '\n';
        return 3;
    }
}
