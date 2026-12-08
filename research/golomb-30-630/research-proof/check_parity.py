"""Replay one surviving parity assignment for each endpoint case."""
from itertools import combinations
import json
import sys

sys.dont_write_bytecode = True
from replay import DATA, weighted_identity, require

# Bit i is 1 when the mark at index i is odd.
PARITIES = [0xC067472, 0x838B342, 0x838B342, 0x81C6C9E]


def main():
    rows, weights = weighted_identity()
    for case, bits in enumerate(PARITIES):
        left, right = json.loads((DATA / f"box{case}.json").read_text())["fixed_ends"]
        ends = dict(enumerate(left))
        ends.update({29-i: 630-v for i, v in enumerate(right)})
        odd = [(bits >> i) & 1 for i in range(30)]
        require(all(odd[i] == v % 2 for i, v in ends.items()), "wrong endpoint parity")
        n_odd = sum(odd)
        odd_count = sum(odd[i] != odd[j] for i, j in combinations(range(30), 2))
        require(odd_count == n_odd * (30-n_odd), "odd distance count")
        known = {(i, j): ends[j]-ends[i] for i, j in combinations(sorted(ends), 2)}
        used = set(known.values())
        available = [[x for x in range(1, 631) if x % 2 == p and x not in used]
                     for p in (0, 1)]
        weighted_min = 0
        for row, weight in zip(rows, weights):
            unknown = [pair for pair in row if pair not in known]
            need_odd = sum(odd[i] != odd[j] for i, j in unknown)
            counts = (len(unknown)-need_odd, need_odd)
            require(all(n <= len(a) for n, a in zip(counts, available)), "parity capacity")
            minimum = sum(known[pair] for pair in row if pair in known)
            minimum += sum(sum(a[:n]) for n, a in zip(counts, available))
            weighted_min += weight * minimum
        slack = 10864 * 630 - weighted_min
        require(slack >= 0, "parity rows would exclude this witness")
        print(f"Case {case}: {n_odd} odd marks, {odd_count} odd distances; "
              f"weighted minimum leaves slack {slack}.")


if __name__ == "__main__":
    main()
