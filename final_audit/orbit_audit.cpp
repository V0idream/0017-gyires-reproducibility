#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Perm = std::array<int, 5>;
using Subset = std::vector<int>;
using Count = std::uint64_t;

void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

struct Action {
    std::vector<Perm> perms;
    int translate[120][120][120]{};  // indexed by left, right, permutation
    int normalized[120][120][120]{}; // right chosen so that the anchor maps to identity

    Action() {
        Perm perm{0, 1, 2, 3, 4};
        do { perms.push_back(perm); }
        while (std::next_permutation(perm.begin(), perm.end()));
        for (int left = 0; left < 120; ++left) {
            for (int right = 0; right < 120; ++right) {
                for (int index = 0; index < 120; ++index) {
                    for (int i = 0; i < 5; ++i) {
                        perm[i] = perms[left][perms[index][perms[right][i]]];
                    }
                    int image = std::lower_bound(perms.begin(), perms.end(), perm) - perms.begin();
                    translate[left][right][index] = image;
                    if (image == 0) {
                        // Fill these after constructing the entire action.
                        anchors[left][index] = right;
                    }
                }
            }
            for (int anchor = 0; anchor < 120; ++anchor) {
                std::copy_n(translate[left][anchors[left][anchor]], 120,
                            normalized[left][anchor]);
            }
        }
    }

    static Count key(const Subset& subset) {
        Count result = 0;
        for (const int index : subset) result = result * 128 + index;
        return result;
    }

    std::pair<Count, int> identify(const Subset& subset) const {
        Count least = UINT64_MAX;
        int stabilizer = 0;
        std::array<int, 6> image{};
        for (const int anchor : subset) {
            for (int left = 0; left < 120; ++left) {
                const int* row = normalized[left][anchor];
                for (std::size_t i = 0; i < subset.size(); ++i) image[i] = row[subset[i]];
                std::sort(image.begin(), image.begin() + subset.size());
                Count packed = 0;
                for (std::size_t i = 0; i < subset.size(); ++i) packed = packed * 128 + image[i];
                if (packed < least) {
                    least = packed;
                    stabilizer = 1;
                } else if (packed == least) {
                    ++stabilizer;
                }
            }
        }
        return {least, stabilizer};
    }

    std::array<Count, 7> burnside() const {
        std::array<Count, 7> totals{};
        for (int left = 0; left < 120; ++left) {
            for (int right = 0; right < 120; ++right) {
                std::array<Count, 7> counts{1, 0, 0, 0, 0, 0, 0};
                std::array<bool, 120> seen{};
                for (int start = 0; start < 120; ++start) {
                    if (seen[start]) continue;
                    int length = 0;
                    int next = start;
                    do {
                        seen[next] = true;
                        next = translate[left][right][next];
                        ++length;
                    } while (next != start);
                    for (int k = 6; k >= length; --k) counts[k] += counts[k - length];
                }
                for (int k : {5, 6}) totals[k] += counts[k];
            }
        }
        return totals;
    }

    bool connected(const Subset& subset) const {
        // The identity is present, so contract its matching and test connectivity on five points.
        unsigned seen = 1;
        unsigned previous;
        do {
            previous = seen;
            for (int index : subset) {
                for (int i = 0; i < 5; ++i) {
                    const unsigned edge = (1u << i) | (1u << perms[index][i]);
                    if (edge & seen) seen |= edge;
                }
            }
        } while (previous != seen);
        return seen == 31;
    }

    bool latin(const Subset& subset, int omit) const {
        for (int i = 0; i < 5; ++i) {
            unsigned occupied = 0;
            for (int j = 0; j < static_cast<int>(subset.size()); ++j) {
                if (j != omit) occupied |= 1u << perms[subset[j]][i];
            }
            if (occupied != 31) return false;
        }
        return true;
    }

private:
    int anchors[120][120]{};
};

int tree_depth(const std::string& tree, std::size_t& pos, Count& leaves, int edges) {
    require(pos < tree.size(), "Incomplete tree");
    const char node = tree[pos++];
    if (node == 'L') {
        ++leaves;
        return 0;
    }
    const char first = edges == 10 ? '0' : 'a';
    require(node >= first && node < first + edges, "Invalid internal node");
    const int left = tree_depth(tree, pos, leaves, edges);
    const int right = tree_depth(tree, pos, leaves, edges);
    return 1 + std::max(left, right);
}

struct Totals {
    Count subsets = 0;
    Count orbits = 0;
    Count leaves = 0;
    int depth = 0;
};

void verify_tree(const std::string& tree, Totals& totals, int edges) {
    std::size_t pos = 0;
    const int depth = tree_depth(tree, pos, totals.leaves, edges);
    require(pos == tree.size(), "Trailing tree elements");
    totals.depth = std::max(totals.depth, depth);
}

enum class Kind { five, latin, ordinary };

Totals check_file(const Action& action, const std::string& path, Kind kind,
                  std::set<Count>& orbit_keys) {
    Totals totals;
    std::ifstream input(path);
    require(input.is_open(), "Cannot open " + path);
    std::string line;
    const int k = kind == Kind::five ? 5 : 6;
    while (std::getline(input, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream fields(line);
        Subset subset(k, 0);
        for (int i = 1; i < k; ++i) {
            require(bool(fields >> subset[i]), "Missing permutation");
            require(subset[i] > 0 && subset[i] < 120, "Permutation out of range");
        }
        auto ordered = subset;
        std::sort(ordered.begin(), ordered.end());
        require(std::adjacent_find(ordered.begin(), ordered.end()) == ordered.end(),
                "Repeated permutation");
        const auto [canonical, stabilizer] = action.identify(subset);
        require(orbit_keys.insert(canonical).second, "Duplicate orbit");
        require(stabilizer > 0 && 14400 % stabilizer == 0, "Invalid stabilizer");
        totals.subsets += 14400 / stabilizer;
        ++totals.orbits;
        if (kind == Kind::five) {
            std::string tree;
            require(bool(fields >> tree), "Missing order-five tree");
            if (tree == "LATIN") {
                require(action.latin(subset, -1), "Incorrect Latin marker");
                std::cout << "Five-permutation Latin representative " << canonical
                          << " stabilizer " << stabilizer << '\n';
            } else {
                verify_tree(tree, totals, 10);
            }
        } else {
            require(action.connected(subset), "Disconnected certificate support");
            int listed_stabilizer;
            require(bool(fields >> listed_stabilizer) && listed_stabilizer == stabilizer,
                    "Wrong declared stabilizer");
            int omitted = -1;
            if (kind == Kind::latin) {
                require(bool(fields >> omitted) && omitted >= 0 && omitted < k,
                        "Bad Latin deletion index");
                require(action.latin(subset, omitted), "Bad Latin deletion");
            } else {
                for (int i = 0; i < k; ++i) require(!action.latin(subset, i), "Unmarked Latin");
            }
            for (int i = 0; i < (kind == Kind::latin ? 120 : 1); ++i) {
                std::string tree;
                require(bool(fields >> tree), "Missing tree");
                verify_tree(tree, totals, 15);
            }
        }
        std::string trailing;
        require(!(fields >> trailing), "Unexpected trailing field");
    }
    std::cout << path << " | orbits " << totals.orbits << " | subsets " << totals.subsets
              << " | leaves " << totals.leaves << " | depth " << totals.depth << '\n';
    return totals;
}

void choose_block(const Action& action, const Subset& allowed, int next, Subset& selected,
                  std::map<Count, int>& orbits) {
    if (selected.size() == 6) {
        const auto [key, stabilizer] = action.identify(selected);
        const auto [entry, inserted] = orbits.emplace(key, stabilizer);
        require(inserted || entry->second == stabilizer, "Inconsistent block stabilizer");
        return;
    }
    for (int i = next; i + (6 - static_cast<int>(selected.size())) <= static_cast<int>(allowed.size()); ++i) {
        selected.push_back(allowed[i]);
        choose_block(action, allowed, i + 1, selected, orbits);
        selected.pop_back();
    }
}

int main(int argc, char** argv) {
    try {
        require(argc == 3, "Expected K5 certificate and K6 file manifest");
        static const Action action;
        const auto totals = action.burnside();
        require(totals[5] == 14400ULL * 13710 && totals[6] == 14400ULL * 256751,
                "Incorrect Burnside totals");
        std::cout << "Burnside fixed-subset sums " << totals[5] << " and " << totals[6] << '\n';
        std::set<Count> five, six;
        const auto k5 = check_file(action, argv[1], Kind::five, five);
        require(k5.orbits == 13710 && k5.subsets == 190578024 && k5.leaves == 149771,
                "Incorrect K5 coverage");
        std::ifstream manifest(argv[2]);
        require(manifest.is_open(), "Cannot open file manifest");
        std::string path;
        Count certified_subsets = 0;
        Count leaves = 0;
        while (manifest >> path) {
            const Kind kind = path.find("latin19") == std::string::npos ? Kind::ordinary : Kind::latin;
            const auto batch = check_file(action, path, kind, six);
            certified_subsets += batch.subsets;
            leaves += batch.leaves;
        }
        require(six.size() == 256415 && certified_subsets == 3649288560ULL, "Incorrect certified coverage");
        std::map<Count, int> disconnected;
        for (const int size : {1, 2}) {
            Subset allowed, selected{0};
            for (int index = 0; index < 120; ++index) {
                bool preserves = true;
                for (int i = 0; i < size; ++i) preserves &= action.perms[index][i] < size;
                if (preserves) allowed.push_back(index);
            }
            choose_block(action, allowed, 1, selected, disconnected);
        }
        Count disconnected_subsets = 0;
        for (const auto& [key, stabilizer] : disconnected) {
            require(six.insert(key).second, "Disconnected orbit occurs in coefficient certificates");
            require(14400 % stabilizer == 0, "Invalid disconnected stabilizer");
            disconnected_subsets += 14400 / stabilizer;
        }
        std::cout << "Disconnected orbits " << disconnected.size()
                  << " | subsets " << disconnected_subsets << '\n';
        require(disconnected.size() == 336 && disconnected_subsets == 3456900, "Wrong disconnected census");
        require(six.size() == 256751 && certified_subsets + disconnected_subsets == 3652745460ULL,
                "Wrong six-permutation coverage");
        std::cout << "TOTAL | orbits " << six.size() << " | subsets "
                  << certified_subsets + disconnected_subsets << " | leaves " << leaves << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
