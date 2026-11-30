// Exhaustive upper-bound verification. Build with C++17; no dependencies.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {
constexpr int alphabet = 3, max_length = 8, min_distance = 6;
constexpr int target = 8;  // Number of long words required by a nine-word code.
using std::string;
using std::vector;

void generate(string& prefix, vector<string>& words) {
    if (prefix.size() >= min_distance) words.push_back(prefix);
    if (prefix.size() == max_length) return;
    for (int symbol = 0; symbol < alphabet; ++symbol) {
        prefix.push_back(static_cast<char>('0' + symbol));
        generate(prefix, words);
        prefix.pop_back();
    }
}

// Standard edit-distance recurrence on prefixes. The graph uses only words
// of length at most max_length, so rows fit in fixed arrays.
int distance(const string& first, const string& second) {
    std::array<int, max_length + 1> row{};
    std::iota(row.begin(), row.end(), 0);
    for (size_t i = 0; i < first.size(); ++i) {
        int diagonal = row[0];
        row[0] = static_cast<int>(i) + 1;
        for (size_t j = 0; j < second.size(); ++j) {
            int above = row[j + 1];
            row[j + 1] = std::min({above + 1, row[j] + 1,
                                    diagonal + (first[i] != second[j])});
            diagonal = above;
        }
    }
    return row[second.size()];
}

struct Graph {
    vector<vector<bool>> adjacent;
    vector<int> degree;
    std::uint64_t edges = 0;

    explicit Graph(const vector<string>& words)
        : adjacent(words.size(), vector<bool>(words.size())), degree(words.size()) {
        for (size_t i = 0; i < words.size(); ++i) {
            for (size_t j = 0; j < i; ++j) {
                if (distance(words[i], words[j]) < min_distance) continue;
                adjacent[i][j] = adjacent[j][i] = true;
                ++degree[i];
                ++degree[j];
                ++edges;
            }
        }
    }
};

// Try to build a clique of the requested size. Assign the first available
// color to each candidate. Each color class is a set of incompatible vertices.
bool has_clique(const Graph& graph, const vector<int>& candidates, int needed) {
    if (static_cast<int>(candidates.size()) < needed) return false;
    if (needed == 1) return true;
    vector<vector<int>> classes;
    for (int v : candidates) {
        size_t color = 0;
        for (; color < classes.size(); ++color) {
            const auto& group = classes[color];
            if (std::none_of(group.begin(), group.end(),
                    [&](int u) { return graph.adjacent[v][u]; })) break;
        }
        if (color == classes.size()) classes.emplace_back();
        classes[color].push_back(v);
    }
    // Every clique uses at most one vertex per color. Partition by its last
    // (highest) color and by the vertex it uses in that color.
    for (int c = static_cast<int>(classes.size()) - 1; c >= needed - 1; --c) {
        for (int v : classes[c]) {
            vector<int> neighbors;
            for (int k = 0; k < c; ++k) {
                for (int u : classes[k]) {
                    if (graph.adjacent[v][u]) neighbors.push_back(u);
                }
            }
            if (has_clique(graph, neighbors, needed - 1)) return true;
        }
    }
    return false;
}
}  // namespace

int main() {
    vector<string> words;
    string prefix;
    generate(prefix, words);
    Graph graph(words);
    std::cout << "Vertices: " << words.size() << "\nEdges: " << graph.edges << std::endl;
    vector<int> order(words.size());
    std::iota(order.begin(), order.end(), 0);
    std::stable_sort(order.begin(), order.end(),
        [&](int a, int b) { return graph.degree[a] < graph.degree[b]; });

    // Every clique has a unique earliest vertex in this order.
    for (size_t i = 0; i < order.size(); ++i) {
        vector<int> later_neighbors;
        for (size_t j = order.size(); j > i + 1; --j) {
            if (graph.adjacent[order[i]][order[j - 1]]) later_neighbors.push_back(order[j - 1]);
        }
        if (has_clique(graph, later_neighbors, target - 1)) {
            std::cerr << "Found eight compatible long words; upper bound fails.\n";
            return 1;
        }
    }
    std::cout << "All roots checked: " << order.size() << "\nNo clique of size 8.\n";
}
