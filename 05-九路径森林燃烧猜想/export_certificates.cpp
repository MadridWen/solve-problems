// Each input row is a round number followed by nine sorted lengths.
// Output is one Lean mask list per input row, or [] for a count obstruction.
#include "partition_solver.hpp"

#include <iostream>
#include <sstream>
#include <string>

int main() {
    try {
        for (std::string line; std::getline(std::cin, line); ) {
            std::istringstream row(line);
            int rounds;
            std::vector<int> lengths(9);
            if (!(row >> rounds))
                throw std::invalid_argument("missing round");
            for (int& length : lengths)
                if (!(row >> length))
                    throw std::invalid_argument("expected nine lengths");
            std::string extra;
            if (row >> extra || rounds < 1 || rounds > 36 ||
                !std::is_sorted(lengths.begin(), lengths.end()) ||
                lengths.front() < 68 ||
                std::accumulate(lengths.begin(), lengths.end(), 0LL) != rounds * rounds)
                throw std::invalid_argument("invalid nine-path forest");

            int need = 0;
            for (int length : lengths)
                need += partition_solver::minimum_sources(length, rounds);
            if (need > rounds) {
                std::cout << "[]\n";
                continue;
            }
            const auto masks = partition_solver::checked_partition(rounds, lengths);
            if (!masks)
                throw std::runtime_error("no partition found for compatible forest: " + line);
            std::cout << '[';
            for (std::size_t i = 0; i < masks->size(); ++i)
                std::cout << (i ? ", " : "") << (*masks)[i];
            std::cout << "]\n";
        }
        if (!std::cin.eof())
            throw std::runtime_error("could not read input");
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
