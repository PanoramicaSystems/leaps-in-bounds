"""Exhaustively test five map bounds on all 14 shapes m >= 1, n >= 2, mn <= 9.

Place this file beside check_small.py and cores.py. Run python3 -B check_core.py.
Uses the Python 3.9+ standard library. The stack test uses the labelled, four-edge
noncrossing model cited in check_small.py. No recurrence is used to enumerate
the codes. The five counts exclude the common stamp multiplier.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial

from check_small import crease_groups, legal_stacks, matchings, openings, require
from cores import counts


@lru_cache(None)
def intervals(size, ends):
    """All nonempty cyclic intervals with no endpoint, including wraparound."""
    result = []
    for start in range(size):
        cells = set()
        for offset in range(size):
            x = (start + offset) % size
            if x in ends:
                break
            cells.add(x)
            result.append(frozenset(cells))
    return result


def endpoint_pairs(size, ends, a, b):
    """Walk from each unused end. Preserve parallel edges in adjacency lists."""
    adj = [[] for _ in range(size)]
    for x, y in a + b:
        adj[x].append(y)
        adj[y].append(x)
    for i, neighbors in enumerate(adj):
        require(len(neighbors) == (1 if i in ends else 2), ('degree', i))
    pairs, used = [], set()
    for start in sorted(ends):
        if start in used:
            continue
        used.add(start)
        prev, cur = start, adj[start][0]
        while cur not in ends:
            require(cur not in used, ('repeated interior vertex', cur))
            used.add(cur)
            left, right = adj[cur]
            prev, cur = cur, (right if left == prev else left)
        require(cur not in used, ('repeated endpoint', cur))
        used.add(cur)
        pairs.append((start, cur))
    require(2*len(pairs) == len(ends), ('path count', pairs))
    # Remaining degree-two components are cycles, including paired parallel edges.
    return tuple(pairs), len(used) < size


def survives(size, n, ends, a, b):
    peak_ok = not any(y == x+1 and (x, y) in b for x, y in a)
    arcs = a + b
    core_ok = all(any((x in interval) != (y in interval) for x, y in arcs)
                  for interval in intervals(size, ends))
    require(peak_ok or not core_ok, ('peak implication', a, b))
    separate = not any(x in ends and y in ends for x, y in a)
    if n == 2:
        require(not separate, ('missing width-two exception', a, b))
    return peak_ok, core_ok, core_ok and (n == 2 or separate)


def check_stacks(m, n):
    """Directly test each real folding, not just the final cardinality."""
    size = m*n
    groups = crease_groups(m, n)[:2]
    seen, needed = set(), set()
    stamps = set(legal_stacks(1, m))
    for s in legal_stacks(m, n):
        first = frozenset(s[::n])
        last = frozenset(s[n-1::n])
        ends = first | last
        a, b = [tuple(sorted((min(s[u], s[v]), max(s[u], s[v]))
                             for u, v in group)) for group in groups]
        require(all(survives(size, n, ends, a, b)), ('real stack removed', s))
        pairs, cycles = endpoint_pairs(size, ends, a, b)
        require(not cycles and all((x in first) != (y in first) for x, y in pairs),
                ('real stack path', s))
        ranks = tuple(sorted(first).index(x) for x in s[::n])
        key = (first, last, openings(a), openings(b))
        require(ranks in stamps and (key, ranks) not in seen, ('stamp or collision', s))
        seen.add((key, ranks))
        needed.add(key)
    return len(seen), needed, len(stamps)


def enumerate_codes(m, n, needed):
    """Construct each endpoint union, then try every first/last labelling."""
    size = m*n
    levels = tuple(range(size))
    totals = [0]*5
    uncoloured = cyclic = retained_cyclic = 0
    for chosen in combinations(levels, 2*m):
        ends = frozenset(chosen)
        # Even width has an A matching on all levels and a B matching on
        # the non-endpoints. The matchings do not depend on endpoint colours.
        # For odd width the choices depend on the first/last labelling.
        even_labels = {}
        for picks in combinations(chosen, m):
            first = frozenset(picks)
            last = ends - first
            a_levels = tuple(x for x in levels if n % 2 == 0 or x not in last)
            b_levels = tuple(x for x in levels if x not in first and
                             (n % 2 == 1 or x not in last))
            for a, b in product(matchings(a_levels), matchings(b_levels)):
                peak, core, both = survives(size, n, ends, a, b)
                # The odd-width bound retains all surviving labels, including
                # potential paths joining endpoints of the same colour.
                oriented = both
                if n % 2 == 0:
                    pairs, cycles = endpoint_pairs(size, ends, a, b)
                    valid = all((x in first) != (y in first) for x, y in pairs)
                    oriented = both and valid
                    if (a, b) not in even_labels:
                        even_labels[a, b] = [0, 0]
                        uncoloured += 1
                        cyclic += int(cycles)
                        retained_cyclic += int(cycles and both)
                    entry = even_labels[a, b]
                    entry[0] += 1
                    entry[1] += int(valid)
                for i, flag in enumerate((True, peak, core, both, oriented)):
                    totals[i] += int(flag)
                if oriented:
                    needed.discard((first, last, openings(a), openings(b)))
        for key, entry in even_labels.items():
            require(entry == [comb(2*m, m), 2**m], ('labels', m, n, key, entry))
    require(not needed, ('missing legal codes', m, n, len(needed)))
    return tuple(totals), (uncoloured, cyclic, retained_cyclic)


def main():
    print('m n legal raw peaks core separated oriented stamp_times_oriented')
    grand = [0]*10
    for m in range(1, 5):
        for n in range(2, 9//m+1):
            legal, needed, stamps = check_stacks(m, n)
            brute, audit = enumerate_codes(m, n, needed)
            expected = counts(m, n)
            require(brute == expected, ('recurrence', m, n, brute, expected))
            require(legal <= stamps * brute[-1], ('bound', m, n))
            print(m, n, legal, *brute, stamps * brute[-1])
            for i, x in enumerate((factorial(m*n), legal, *brute, *audit)):
                grand[i] += x
    require(grand[-1] > 0, 'no surviving cycle case tested')
    print('PASS. Totals for permutations, legal stacks, raw, peaks, core, separated, oriented')
    print(*grand[:7])
    print('Even widths only, uncoloured matching pairs, pairs with cycles,')
    print('and pairs with cycles passing both the core and separation checks')
    print(*grand[7:])


if __name__ == '__main__':
    main()
