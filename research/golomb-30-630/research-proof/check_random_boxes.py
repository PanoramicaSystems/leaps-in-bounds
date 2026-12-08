#!/usr/bin/env python3
"""Check the C++ search against Cartesian enumeration on 400 small boxes."""

from itertools import product
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
from time import monotonic

sys.dont_write_bytecode = True
from replay import require, run_search, valid_ruler


def sample_box(random):
    size = random.randrange(3, 8)
    diameter = random.randrange(size, 29)
    fixed = {0: 0, size - 1: diameter}
    if size >= 5 and random.randrange(2):
        index = random.randrange(1, size - 1)
        value = random.randrange(1, diameter)
        if 2 * value != diameter:
            fixed[index] = value

    bounds = []
    for index in range(1, size - 1):
        if index in fixed:
            continue
        low = random.randrange(1, diameter)
        high = random.randrange(low, min(diameter, low + 4) + 1)
        bounds.append((index, low, high))
    return size, diameter, fixed, bounds


def has_ruler_by_enumeration(size, fixed, bounds):
    intervals = [range(low, high + 1) for _, low, high in bounds]
    for values in product(*intervals):
        marks = dict(fixed)
        for (index, _, _), value in zip(bounds, values):
            marks[index] = value
        if valid_ruler([marks[i] for i in range(size)]):
            return True
    return False


def main():
    started = monotonic()
    random = Random(631)
    positive = 0
    with tempfile.TemporaryDirectory() as folder:
        binary = Path(folder) / "search-with-ubsan"
        source = Path(__file__).with_name("box_search.cpp")
        subprocess.run(
            ["c++", "-std=c++17", "-O1", "-g", "-fsanitize=undefined",
             "-fno-sanitize-recover=all", str(source), "-o", str(binary)],
            check=True,
        )
        for _ in range(400):
            size, diameter, fixed, bounds = sample_box(random)
            expected = has_ruler_by_enumeration(size, fixed, bounds)
            outcome, _ = run_search(binary, size, diameter, fixed, bounds)
            require(outcome.startswith("Ruler") == expected, "search disagrees with enumeration")
            if expected:
                positive += 1
                marks = list(map(int, outcome.split()[1:]))
                require(valid_ruler(marks), "returned witness has a repeated distance")
                require(all(marks[i] == x for i, x in fixed.items()), "fixed coordinate changed")
                require(all(l <= marks[i] <= h for i, l, h in bounds), "witness outside bounds")
    print(f"400 boxes passed, including {positive} solvable and {400-positive} impossible. "
          f"Elapsed {monotonic()-started:.2f} s.")


if __name__ == "__main__":
    main()
