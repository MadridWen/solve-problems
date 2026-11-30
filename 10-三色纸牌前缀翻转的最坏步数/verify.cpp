// g++ -O3 -std=c++17 -Wall -Wextra -pedantic verify.cpp -o verify
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using std::array;
using std::string;
using std::vector;

constexpr int max_n = 16;
constexpr int max_suffix = 5;
using Bits = array<std::uint64_t, 4>;  // 3^5 = 243 possible suffixes.
using Count = std::uint64_t;

int encode(const string& word) {
    int code = 0;
    for (char c : word) code = 3 * code + (c - '0');
    return code;
}

struct Vertex {
    int code;
    array<int, max_n + 1> neighbor{};
};

struct Graph {
    int n;
    array<int, max_n + 1> power{};
    vector<Vertex> vertices;

    Graph(int a, int b, int c) : n(a + b + c) {
        power[0] = 1;
        for (int i = 1; i <= n; ++i) power[i] = 3 * power[i - 1];
        vector<int> index(power[n], -1);
        string word = string(a, '0') + string(b, '1') + string(c, '2');
        do {
            int code = encode(word);
            index[code] = static_cast<int>(vertices.size());
            vertices.push_back({code, {}});
        } while (std::next_permutation(word.begin(), word.end()));
        for (auto& v : vertices) {
            for (int k = 2; k <= n; ++k) {
                std::reverse(word.begin(), word.begin() + k);
                v.neighbor[k] = index.at(encode(word));
                if (v.neighbor[k] < 0) throw std::logic_error("unknown neighbor");
                std::reverse(word.begin(), word.begin() + k);
            }
            std::next_permutation(word.begin(), word.end());
        }
    }

    int suffix(int v, int k) const { return vertices[v].code % power[k]; }

    vector<int> distances(int start) const {
        vector<int> queue{start}, dist(vertices.size(), -1);
        dist[start] = 0;
        for (size_t i = 0; i < queue.size(); ++i) {
            int v = queue[i];
            for (int k = 2; k <= n; ++k) {
                int u = vertices[v].neighbor[k];
                if (dist[u] >= 0) continue;
                dist[u] = dist[v] + 1;
                queue.push_back(u);
            }
        }
        if (queue.size() != vertices.size()) throw std::logic_error("disconnected");
        return dist;
    }
};

void check(bool condition, const string& message) {
    if (!condition) throw std::runtime_error(message);
}

// reach[k][d][v] encodes the k-symbol endings reachable in at most d flips.
using Reach = array<vector<vector<Bits>>, max_suffix + 1>;

Reach suffix_balls(const Graph& g) {
    Reach reach;
    for (int k = 1; k <= max_suffix; ++k) {
        auto& layers = reach[k];
        layers.resize(k + 1, vector<Bits>(g.vertices.size()));
        for (size_t v = 0; v < g.vertices.size(); ++v) {
            int ending = g.suffix(v, k);
            layers[0][v][ending / 64] |= std::uint64_t{1} << (ending % 64);
        }
        int blocks = (g.power[k] + 63) / 64;
        for (int d = 1; d <= k; ++d) {
            const auto& prev = layers[d - 1];
            for (size_t v = 0; v < g.vertices.size(); ++v) {
                auto& bits = layers[d][v];
                bits = prev[v];
                for (int j = 2; j <= g.n; ++j) {
                    const auto& other = prev[g.vertices[v].neighbor[j]];
                    for (int w = 0; w < blocks; ++w) bits[w] |= other[w];
                }
            }
        }
    }
    return reach;
}

bool can_match_ending(const Graph& g, const Reach& reach, int v, int ending) {
    for (int k = 1; k <= max_suffix; ++k) {
        int q = ending % g.power[k];
        if ((reach[k][k][v][q / 64] >> (q % 64)) & 1U) return true;
    }
    return false;
}

bool can_meet_at_ending(const Graph& g, const Reach& reach, int s, int t) {
    for (int k = 2; k <= max_suffix; ++k) {
        for (int d = 1; d < k; ++d) {
            const auto& left = reach[k][d][s];
            const auto& right = reach[k][k - d][t];
            for (int w = 0; w < (g.power[k] + 63) / 64; ++w)
                if (left[w] & right[w]) return true;
        }
    }
    return false;
}

// Expand actual paths from both endpoints. Also accept a common suffix of
// length d after d total layers if at least four positions remain.
class PairSearch {
    const Graph& g;
    vector<int> from_s, from_t, suffix_mark;
    int run = 0, layer = 0;
public:
    explicit PairSearch(const Graph& graph)
        : g(graph), from_s(g.vertices.size()), from_t(g.vertices.size()),
          suffix_mark(g.power[g.n - 4]) {}

    bool within_bound(int s, int t) {
        if (s == t) return true;
        ++run;
        vector<int> left{s}, right{t};
        from_s[s] = from_t[t] = run;
        for (int d = 1; d <= g.n - 1; ++d) {
            bool expand_left = left.size() <= right.size();
            auto& frontier = expand_left ? left : right;
            auto& seen = expand_left ? from_s : from_t;
            const auto& opposite = expand_left ? from_t : from_s;
            vector<int> next;
            for (int v : frontier) {
                for (int j = 2; j <= g.n; ++j) {
                    int u = g.vertices[v].neighbor[j];
                    if (opposite[u] == run) return true;
                    if (seen[u] == run) continue;
                    seen[u] = run;
                    next.push_back(u);
                }
            }
            frontier.swap(next);
            if (d > max_suffix && g.n - d >= 4) {
                ++layer;
                for (int v : left) suffix_mark[g.suffix(v, d)] = layer;
                for (int v : right)
                    if (suffix_mark[g.suffix(v, d)] == layer) return true;
            }
        }
        return false;
    }
};

struct Stats {
    Count profiles = 0, majority = 0, small_bfs = 0;
    Count structured_pairs = 0, candidates = 0, pair_searches = 0;
};

void verify_large(const Graph& g, Stats& stats) {
    auto reach = suffix_balls(g);
    int endings = g.power[max_suffix];
    // bad[q][r] lists sources ending in q unable to match any suffix of r
    // of length k in <= k moves, for all k from 1 through max_suffix.
    vector<vector<vector<int>>> bad(endings, vector<vector<int>>(endings));
    for (int r = 0; r < endings; ++r)
        for (size_t v = 0; v < g.vertices.size(); ++v)
            if (!can_match_ending(g, reach, v, r))
                bad[g.suffix(v, max_suffix)][r].push_back(v);

    PairSearch search(g);
    for (int q = 0; q < endings; ++q) {
        // Equal endings are already certified. Swapping endpoints is free.
        for (int r = q + 1; r < endings; ++r) {
            const auto& sources = bad[q][r];
            const auto& targets = bad[r][q];
            stats.candidates += Count(sources.size()) * targets.size();
            for (int s : sources) {
                for (int t : targets) {
                    if (can_meet_at_ending(g, reach, s, t)) continue;
                    ++stats.pair_searches;
                    check(search.within_bound(s, t),
                          "uncertified pair (base-3 codes in decimal) " +
                          std::to_string(g.vertices[s].code) + " " +
                          std::to_string(g.vertices[t].code));
                }
            }
        }
    }
    Count size = g.vertices.size();
    stats.structured_pairs += size * (size - 1) / 2;
}

int main() {
    std::cout << "n profiles strict_majority small_bfs_sources "
                 "suffix_method_pairs one_sided_survivors pair_searches "
                 "lower_witness_distance\n";
    for (int n = 4; n <= max_n; ++n) {
        Stats stats;
        // Renaming symbols preserves all flip paths.
        for (int a = n - 2; a >= (n + 2) / 3; --a) {
            for (int b = std::min(a, n - a - 1); b >= (n - a + 1) / 2; --b) {
                int c = n - a - b;
                ++stats.profiles;
                if (a > n / 2) {
                    ++stats.majority;
                    continue;
                }
                Graph g(a, b, c);
                if (n >= 9) {
                    verify_large(g, stats);
                } else {
                    for (size_t s = 0; s < g.vertices.size(); ++s) {
                        auto distances = g.distances(s);
                        check(*std::max_element(distances.begin(), distances.end()) <= n - 1,
                              "small upper bound failed");
                        ++stats.small_bfs;
                    }
                }
            }
        }
        // The sorted permutation is vertex 0. Check the paper's extremal pair
        // independently of the suffix-based upper-bound search.
        string witness = n % 2 ? "2" : "01";
        while (static_cast<int>(witness.size()) < n)
            witness += n % 2 ? "01" : "21";
        int zeros = std::count(witness.begin(), witness.end(), '0');
        int ones = std::count(witness.begin(), witness.end(), '1');
        Graph lower(zeros, ones, n - zeros - ones);
        int code = encode(witness);
        auto it = std::find_if(lower.vertices.begin(), lower.vertices.end(),
                               [code](const Vertex& v) { return v.code == code; });
        check(it != lower.vertices.end(), "missing lower-bound witness");
        int distance = lower.distances(0).at(it - lower.vertices.begin());
        check(distance == n - 1, "lower bound failed");
        std::cout << n << ' ' << stats.profiles << ' ' << stats.majority << ' '
                  << stats.small_bfs << ' ' << stats.structured_pairs << ' '
                  << stats.candidates << ' ' << stats.pair_searches << ' '
                  << distance << std::endl;
    }
}
