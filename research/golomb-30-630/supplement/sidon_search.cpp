// Exhaust coordinate intervals by keeping every unordered mark sum distinct.
// The input format is described in README.md. No third-party dependencies.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr int maxDiameter = 680;
constexpr int bitWords = 23;
constexpr int coordinateWords = (maxDiameter + 64) / 64;

void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

struct Bits {
    std::array<Word, bitWords> data{};

    Word word(int n) const {
        return n >= 0 && n < bitWords ? data[n] : 0;
    }
    // Extract the 64 bits starting at any integer index. Space outside the
    // allocated range represents zero, including across a negative start.
    Word window(int start) const {
        int block = start / 64;
        int shift = start % 64;
        if (shift < 0) {
            --block;
            shift += 64;
        }
        if (shift == 0) return word(block);
        return (word(block) >> shift) | (word(block + 1) << (64 - shift));
    }
    bool has(int i) const { return (data[i / 64] >> (i % 64)) & 1; }
    void insert(int i) { data[i / 64] |= Word{1} << (i % 64); }
};

struct State {
    Bits sums;                // a+b for assigned a,b, with a=b allowed
    Bits differences;         // maxDiameter+a-b for assigned a,b, and the centre
    Bits points;
    Bits reflected;           // maxDiameter-a for each assigned a
    std::array<Bits, 2> half; // floor(a/2), grouped by parity of a
    Bits live;                // sites that can still be inserted
};

State empty_state(int diameter) {
    State s;
    for (int i = 0; i <= diameter; ++i) s.live.insert(i);
    s.differences.insert(maxDiameter);
    return s;
}

// Four translated sets describe every site y that ceases to be eligible on
// inserting x. Their derivation, including the double 2y, is in the README.
void update_sites(const State &old, int x, Bits &live) {
    for (int k = 0; k < coordinateWords; ++k) {
        int t = 64 * k;
        Word forbidden = old.sums.window(t + x)
            | old.differences.window(t - x + maxDiameter)
            | old.reflected.window(t - 2 * x + maxDiameter)
            | old.half[x % 2].window(t - (x + 1) / 2);
        live.data[k] = old.live.data[k] & ~forbidden;
    }
}

void update_sets(const State &old, int x, State &next) {
    next.points = old.points;
    next.points.insert(x);
    next.reflected = old.reflected;
    next.reflected.insert(maxDiameter - x);
    next.half = old.half;
    next.half[x % 2].insert(x / 2);
    for (int k = 0; k < bitWords; ++k) {
        int t = 64 * k;
        next.sums.data[k] = old.sums.word(k) | old.points.window(t - x);
        next.differences.data[k] = old.differences.word(k)
            | old.points.window(t - maxDiameter + x) | old.reflected.window(t - x);
    }
    next.sums.insert(2 * x);
}

struct Range {int index, low, high;};
struct Choice {int slot; Word values;};

struct Search {
    std::vector<Range> ranges;
    std::array<int, 30> assignment{};
    std::array<std::uint64_t, 31> visits{};
    int count{};

    Choice smallest(const Bits &live, unsigned remaining) const {
        Choice best{-1, 0};
        int minimum = 65;
        while (remaining != 0) {
            int slot = std::countr_zero(remaining);
            remaining &= remaining - 1;
            const auto &r = ranges[slot];
            int width = r.high - r.low + 1;
            Word rangeMask = width == 64 ? ~Word{0} : (Word{1} << width) - 1;
            Word choices = live.window(r.low) & rangeMask;
            int available = std::popcount(choices);
            if (available <= minimum) {
                best = {slot, choices};
                minimum = available;
            }
            if (!available) break;
        }
        return best;
    }

    bool walk(const State &s, unsigned remaining, Choice selection, int depth) {
        ++visits[depth];
        if (remaining == 0) {
            std::set<int> used;
            for (int i = 0; i < count; ++i)
                for (int j = i; j < count; ++j)
                    require(used.insert(assignment[i] + assignment[j]).second,
                            "sum collision in returned solution");
            return true;
        }
        const Range &r = ranges[selection.slot];
        unsigned remainder = remaining & ~(1U << selection.slot);
        Word values = selection.values;
        while (values) {
            int x = r.low + std::countr_zero(values);
            values &= values - 1;
            State next;
            update_sites(s, x, next.live);
            Choice following = smallest(next.live, remainder);
            if (remainder && !following.values) continue;
            update_sets(s, x, next);
            assignment[r.index] = x;
            if (walk(next, remainder, following, depth + 1)) return true;
        }
        return false;
    }
};

bool directly_admissible(const std::vector<int> &assigned, int y) {
    std::array<bool, maxDiameter + 1> used{};
    for (std::size_t i = 0; i < assigned.size(); ++i) {
        int d = std::abs(y - assigned[i]);
        if (d == 0 || used[d]) return false;
        used[d] = true;
        for (std::size_t j = 0; j < i; ++j) {
            d = std::abs(assigned[i] - assigned[j]);
            if (d == 0 || used[d]) return false;
            used[d] = true;
        }
    }
    return true;
}

void check_updates() {
    std::mt19937 random(631);
    int checks = 0;
    const std::vector<int> record = {
        0,12,32,39,49,82,85,100,147,166,206,207,211,286,302,310,
        316,344,388,399,462,475,500,529,531,552,623,645,671,680
    };
    for (int trial = 0; trial < 501; ++trial) {
        int diameter = trial == 0 ? 680 : 15 + static_cast<int>(random() % 50);
        std::vector<int> order;
        if (trial == 0) order = record;
        else {
            order.resize(diameter + 1);
            std::iota(order.begin(), order.end(), 0);
        }
        std::shuffle(order.begin(), order.end(), random);
        State s = empty_state(diameter);
        std::vector<int> assigned;
        for (int x : order) {
            if (!s.live.has(x)) continue;
            State next;
            update_sites(s, x, next.live);
            update_sets(s, x, next);
            s = next;
            assigned.push_back(x);
            for (int y = 0; y <= diameter; ++y) {
                require(s.live.has(y) == directly_admissible(assigned, y),
                        "translated site mask disagrees with direct distances");
                ++checks;
            }
        }
        if (trial == 0) require(assigned.size() == 30, "lost a length-680 control mark");
    }
    std::cout << checks << " site decisions matched direct positive-distance enumeration.\n";
}

int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "--test-updates") {
            check_updates();
            return 0;
        }
        require(argc == 1, "unknown option");
        int diameter, fixed;
        Search search;
        require(bool(std::cin >> search.count >> diameter >> fixed), "missing dimensions");
        require(0 < search.count && search.count <= 30 && 0 <= diameter && diameter <= maxDiameter,
                "dimensions outside supported ranges");
        require(0 <= fixed && fixed <= search.count, "invalid fixed count");
        State start = empty_state(diameter);
        std::array<bool,30> read{};
        for (int k = 0; k < fixed; ++k) {
            int index, x;
            require(bool(std::cin >> index >> x), "missing fixed mark");
            require(0 <= index && index < search.count && !read[index] &&
                    0 <= x && x <= diameter && start.live.has(x), "invalid fixed mark");
            read[index] = true;
            search.assignment[index] = x;
            State next;
            update_sites(start, x, next.live);
            update_sets(start, x, next);
            start = next;
        }
        for (int k = fixed; k < search.count; ++k) {
            Range r;
            require(bool(std::cin >> r.index >> r.low >> r.high), "missing interval");
            require(0 <= r.index && r.index < search.count && !read[r.index] &&
                    0 <= r.low && r.low <= r.high && r.high <= diameter && r.high-r.low < 64,
                    "invalid interval");
            read[r.index] = true;
            search.ranges.push_back(r);
        }
        std::string extra;
        require(!(std::cin >> extra), "unexpected extra input");
        unsigned all = (1U << search.ranges.size()) - 1;
        if (search.walk(start, all, search.smallest(start.live, all), 0)) {
            std::cout << "solution";
            for (int i = 0; i < search.count; ++i) std::cout << ' ' << search.assignment[i];
            std::cout << '\n';
        } else std::cout << "exhausted\n";
        std::cout << "nodes";
        for (int k = 0; k <= search.count-fixed; ++k) std::cout << ' ' << search.visits[k];
        std::cout << '\n';
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
