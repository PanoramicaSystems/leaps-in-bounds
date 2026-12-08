// Enumerate ordered integer marks in proven coordinate intervals.
// Input: mark count, diameter, fixed count; (index,mark) for each fixed
// mark; then (index,low,high) for each remaining mark. The first complete
// ruler, when one exists, is validated independently before being printed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int maxMarks = 30;
constexpr int maxLength = 680;
constexpr int maxWidth = 48;
constexpr int words = maxLength / 64 + 1;

struct Distances {
    std::array<std::uint64_t, words> bits{};
    bool contains(int d) const { return (bits[d / 64] >> (d % 64)) & 1; }
    void insert(int d) { bits[d / 64] |= std::uint64_t{1} << (d % 64); }
    bool intersects(const Distances &other) const {
        for (int k = 0; k < words; ++k)
            if (bits[k] & other.bits[k]) return true;
        return false;
    }
    Distances joined(const Distances &other) const {
        Distances result;
        for (int k = 0; k < words; ++k) result.bits[k] = bits[k] | other.bits[k];
        return result;
    }
};

struct Candidate {
    int mark;
    Distances added;
};
struct Domain {
    int index;
    int size = 0;
    std::array<Candidate,maxWidth> site;
};
struct State {
    int size = 0;
    std::array<Domain,maxMarks> domain;
};

static std::array<State,maxMarks + 1> levels;
static std::array<std::uint64_t,maxMarks + 1> visits{};
static std::array<int,maxMarks> assignment;
static int number, length;

static void require(bool condition) {
    if (!condition) throw std::runtime_error("inconsistent input or invariant");
}

static bool search(int depth, const Distances &used) {
    ++visits[depth];
    const auto &current = levels[depth];
    if (current.size == 0) {
        Distances seen;
        for (int i = 0; i < number; ++i) {
            require(0 <= assignment[i] && assignment[i] <= length);
            for (int j = 0; j < i; ++j) {
                int d = assignment[i] - assignment[j];
                require(d > 0 && !seen.contains(d));
                seen.insert(d);
            }
        }
        return true;
    }
    int smallest = 0;
    for (int k = 1; k < current.size; ++k) {
        if (current.domain[k].size < current.domain[smallest].size) smallest = k;
    }
    const auto &selected = current.domain[smallest];
    for (int s = 0; s < selected.size; ++s) {
        const auto &candidate = selected.site[s];
        const Distances nextUsed = used.joined(candidate.added);
        auto &next = levels[depth + 1];
        next.size = 0;
        bool empty = false;
        for (int k = 0; k < current.size; ++k) {
            if (k == smallest) continue;
            const auto &other = current.domain[k];
            auto &remaining = next.domain[next.size++];
            remaining.index = other.index;
            remaining.size = 0;
            for (int a = 0; a < other.size; ++a) {
                const auto &item = other.site[a];
                const int d = std::abs(item.mark - candidate.mark);
                if (!d || ((selected.index < other.index) != (candidate.mark < item.mark))) continue;
                if (nextUsed.contains(d) || item.added.contains(d) || item.added.intersects(candidate.added)) continue;
                auto &kept = remaining.site[remaining.size++];
                kept = item;
                kept.added.insert(d);
            }
            if (remaining.size == 0) {
                empty = true;
                break;
            }
        }
        if (!empty) {
            assignment[selected.index] = candidate.mark;
            if (search(depth + 1,nextUsed)) return true;
        }
    }
    return false;
}

int main() {
    try {
        int fixedCount;
        require(bool(std::cin >> number >> length >> fixedCount));
        require(1 <= number && number <= maxMarks && 0 <= length && length <= maxLength);
        require(0 <= fixedCount && fixedCount <= number);
        assignment.fill(-1);
        std::array<bool,maxMarks> read{};
        for (int k = 0; k < fixedCount; ++k) {
            int i,x;
            require(bool(std::cin >> i >> x));
            require(0 <= i && i < number && !read[i] && 0 <= x && x <= length);
            read[i] = true;
            assignment[i] = x;
        }
        Distances used;
        for (int i = 0; i < number; ++i) {
            for (int j = 0; j < i; ++j) {
                if (assignment[i] < 0 || assignment[j] < 0) continue;
                int d = assignment[i]-assignment[j];
                require(d > 0 && !used.contains(d));
                used.insert(d);
            }
        }
        for (int k = fixedCount; k < number; ++k) {
            int i,low,high;
            require(bool(std::cin >> i >> low >> high));
            require(0 <= i && i < number && !read[i]);
            require(0 <= low && low <= high && high <= length && high-low+1 <= maxWidth);
            read[i] = true;
            auto &domain = levels[0].domain[levels[0].size++];
            domain.index = i;
            for (int x = low; x <= high; ++x) {
                Distances added;
                bool admissible = true;
                for (int j = 0; j < number; ++j) {
                    if (assignment[j] < 0) continue;
                    int d = std::abs(x-assignment[j]);
                    if (!d || ((i<j)!=(x<assignment[j])) || used.contains(d) || added.contains(d)) {
                        admissible = false;
                        break;
                    }
                    added.insert(d);
                }
                if (admissible) domain.site[domain.size++] = {x,added};
            }
        }
        std::string unexpected;
        require(!(std::cin >> unexpected));
        bool found = search(0,used);
        if (found) {
            std::cout << "Ruler";
            for (int j = 0; j < number; ++j) std::cout << ' ' << assignment[j];
            std::cout << '\n';
        } else {
            std::cout << "Exhausted\n";
        }
        std::cout << "Visits";
        for (int i = 0; i <= number-fixedCount; ++i) std::cout << ' ' << visits[i];
        std::cout << '\n';
        return 0;
    } catch (const std::exception &error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
