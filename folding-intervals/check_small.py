"""Brute-force check of the simultaneous-peak exclusion for m by n maps.

Run python3 -IB check_small.py (standard library, Python 3.9+).
Model: Leaps in Bounds, Statements/Folding.lean, Cross and IsFolding.
https://github.com/daniel-munro/leaps-in-bounds/blob/e7798d4ddd8df83eaf9f3ad03c0753dceba4274a/formal/LeapsInBounds/Statements/Folding.lean

Test all m >= 1, n >= 2 with mn <= 9. The two enumerations use different
objects. One tests *every* assignment of levels to labelled cells. The other
constructs pairs of noncrossing matchings by recursively splitting intervals,
without using the candidate inclusion-exclusion formula to generate them.
These are finite tests, not a proof for larger maps.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def crease_groups(m, n):
    # Row-major cell IDs. The two directions each have two parity classes.
    groups = [[], [], [], []]
    for r, c in product(range(m), range(n)):
        i = r*n + c
        if c + 1 < n:
            groups[c % 2].append((i, i + 1))
        if r + 1 < m:
            groups[2 + r % 2].append((i, i + n))
    return groups


def legal_stacks(m, n):
    # Same-edge creases have distinct ends. They cross iff precisely one
    # end of the second belongs to the open interval of the first.
    rules = [(a, b, c, d) for g in crease_groups(m, n)
             for (a, b), (c, d) in combinations(g, 2)]
    for s in permutations(range(m*n)):
        for a, b, c, d in rules:
            x, y = s[a], s[b]
            if x > y:
                x, y = y, x
            if (x < s[c] < y) != (x < s[d] < y):
                break
        else:
            yield s


@lru_cache(None)
def matchings(levels):
    """Noncrossing perfect matchings, each oriented lower to higher."""
    if not levels:
        return ((),)
    return tuple(((levels[0], levels[i]),) + inner + outer
                 for i in range(1, len(levels), 2)
                 for inner in matchings(levels[1:i])
                 for outer in matchings(levels[i+1:]))


def openings(arcs):
    return tuple(a for a, b in arcs)


def compressed_peaks(arcs):
    active = sorted(x for arc in arcs for x in arc)
    return {active.index(a) for a, b in arcs if active.index(b) == active.index(a) + 1}


def actual_codes(m, n, stamps):
    """Check the stamp factor, injectivity, and the forbidden event."""
    horizontal = crease_groups(m, n)[:2]
    seen = set()
    needed = set()
    false_rejections = 0
    for s in legal_stacks(m, n):
        first = tuple(sorted(s[::n]))
        last = tuple(sorted(s[n-1::n]))
        ranks = tuple(first.index(x) for x in s[::n])
        require(ranks in stamps, ('stamp', m, n, s))
        a, b = [tuple(sorted((min(s[u], s[v]), max(s[u], s[v]))
                             for u, v in group)) for group in horizontal]
        require(not set(a).intersection(b), ('shared edge', m, n, s))
        key = (first, last, openings(a), openings(b))
        require((key, ranks) not in seen, ('collision', m, n, s))
        seen.add((key, ranks))
        needed.add(key)
        # Negative control: same index in the two *compressed* words is
        # not necessarily the same pair of original stack levels.
        if compressed_peaks(a) & compressed_peaks(b):
            false_rejections += 1
    return len(seen), needed, false_rejections


def count_codes(m, n, needed):
    """Enumerate code pairs. Check every order of inclusion-exclusion."""
    levels = tuple(range(m*n))
    moments = [0] * ((m*n - 2*m)//2 + 1)
    kept = 0
    for first in combinations(levels, m):
        rest = tuple(x for x in levels if x not in first)
        for last in combinations(rest, m):
            # Parity zero covers the first column and, for even n, the
            # last. Parity one covers the last only for odd n.
            active0 = levels if n % 2 == 0 else tuple(x for x in levels if x not in last)
            active1 = tuple(x for x in rest if x not in last) if n % 2 == 0 else rest
            for a, b in product(matchings(active0), matchings(active1)):
                hits = sum(y == x + 1 and (x, y) in b for x, y in a)
                for j in range(hits + 1):
                    moments[j] += comb(hits, j)
                if not hits:
                    kept += 1
                    needed.discard((first, last, openings(a), openings(b)))
    require(not needed, ('missing legal codes', m, n, len(needed)))

    def catalan(k):
        return comb(2*k, k) // (k+1)

    N, A, B = m*n, m*(n//2), m*((n-1)//2)
    for j, count in enumerate(moments):
        term = (comb(N-j, j) * comb(N-2*j, m) * comb(N-2*j-m, m)
                * catalan(A-j) * catalan(B-j))
        require(count == term, ('intersection total', m, n, j, count, term))
    require(kept == sum((-1)**j * v for j, v in enumerate(moments)), ('sum', m, n))
    return moments[0], kept


def main():
    print('m n permutations legal stamp_count codes_before codes_after upper_bound wrong_index_losses')
    totals = [0, 0, 0, 0, 0]
    for m in range(1, 5):
        stamps = set(legal_stacks(1, m))
        for n in range(2, 9//m + 1):
            actual, needed, losses = actual_codes(m, n, stamps)
            before, after = count_codes(m, n, needed)
            bound = len(stamps) * after
            require(actual <= bound, ('upper bound', m, n, actual, bound))
            print(m, n, factorial(m*n), actual, len(stamps), before, after, bound, losses)
            for i, v in enumerate((factorial(m*n), actual, before, after, losses)):
                totals[i] += v
    require(totals[-1] > 0, 'negative control did not detect incorrect indexing')
    print('PASS. Totals for permutations, legal stacks, raw codes, retained codes,')
    print('and legal stacks rejected by the deliberately wrong compressed-index test')
    print(*totals)


if __name__ == '__main__':
    main()
