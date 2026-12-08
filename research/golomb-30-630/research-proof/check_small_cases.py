#!/usr/bin/env python3
"""Compare the packaged search against direct enumeration at 2 through 7 marks."""
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from replay import run_search

def distances_are_unique(points):
    measured = set()
    for j in range(len(points)):
        for i in range(j):
            span = points[j] - points[i]
            if span <= 0 or span in measured:
                return False
            measured.add(span)
    return True

def main():
    inputs = positive = 0
    with tempfile.TemporaryDirectory() as folder:
        binary = Path(folder) / "box-search"
        source = Path(__file__).with_name("box_search.cpp")
        subprocess.run(["c++", "-std=c++17", "-O2", str(source), "-o", str(binary)], check=True)
        for count in range(2, 8):
            for length in range(count - 1, 27):
                # All interior positions are available to both implementations.
                first = next((marks for mid in combinations(range(1, length), count - 2)
                             if distances_are_unique(marks := (0, *mid, length))), None)
                bounds = [(i, 1, length - 1) for i in range(1, count - 1)]
                result, _ = run_search(binary, count, length, {0: 0, count - 1: length}, bounds)
                found = result.startswith("Ruler ")
                if found != (first is not None):
                    raise ValueError((count, length, first, result))
                if found:
                    points = tuple(map(int, result.split()[1:]))
                    if (len(points), points[0], points[-1]) != (count, 0, length) or not distances_are_unique(points):
                        raise ValueError((count, length, points))
                positive += int(found)
                inputs += 1
    print(f"{inputs} exhaustive cross-checks agreed, with {positive} attainable and "
          f"{inputs - positive} impossible mark-count/length combinations.")

if __name__ == "__main__":
    main()
