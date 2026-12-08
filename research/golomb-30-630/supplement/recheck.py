#!/usr/bin/env python3
"""Recheck the original pair sets plus every finite case, using independent code."""

import argparse
import ast
from functools import lru_cache
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
PAIRS = tuple(combinations(range(30), 2))
SOURCE_SHA256 = "0864cc9306a96148f60d9e9c528229917279050167d2c62ae6a930a788b407d3"


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def triangular(size):
    return size * (size + 1) // 2


def row_gaps(row):
    """Multiplicity of each consecutive coordinate gap in the selected pairs."""
    coverage = [0] * 29
    for first, last in row:
        for gap in range(first, last):
            coverage[gap] += 1
    return coverage


def recover_shapes(directory):
    binary = (directory / "GolombWeighted30.lean").read_bytes()
    require(hashlib.sha256(binary).hexdigest() == SOURCE_SHA256, "upstream source hash mismatch")
    source = binary.decode()
    rows = []
    for values in re.findall(r'def p30_\d+List :.*?:=\s*(\[.*?\])', source, re.S):
        pairs = ast.literal_eval(values)
        row = set(pairs)
        require(len(row) == len(pairs) and row <= set(PAIRS), "malformed upstream pair set")
        rows.append(row)
    require(len(rows) == 12, "expected twelve upstream rows")
    ident = source[source.index("theorem identity_30"):].split(":= by", 1)[0]
    terms = re.findall(r"(\d+) \* pairSum a p30_(\d+)", ident)
    weight = {int(i): int(multiplier) for multiplier, i in terms}
    require(sorted(weight) == list(range(12)) and len(terms) == 12, "incomplete weighted identity")
    gaps = [row_gaps(r) for r in rows]
    totals = [sum(weight[i] * gaps[i][j] for i in weight) for j in range(29)]
    base = sum(weight[i] * triangular(len(rows[i])) for i in weight)
    require(totals == [10864] * 29 and base == 6841482, "weighted identity failed")
    require(629 * 10864 < base <= 630 * 10864, "base lower bound")
    budget = 630 * 10864 - base

    # The special rows involve only indices within the two sets of four end
    # marks. Verify their expressions independently in the six adjacent gaps.
    # Here x,b,c and y,d,f denote offsets. Values are linear, so testing each
    # of the six coordinate unit vectors verifies each symbolic identity.
    def row_value(row, left, right):
        fixed = dict(enumerate((0, *left)))
        fixed.update({29 - i: -v for i, v in enumerate((0, *right))})
        require(all((i < 4 and j < 4) or (i >= 26 and j >= 26) for i, j in row),
                "cross-end pair in local row")
        return sum(fixed[j] - fixed[i] for i, j in row)

    for index in range(6):
        x, b, c, y, d, f = [int(j == index) for j in range(6)]
        for i, expected in ((9, x + y), (0, 2*(b+d)), (5, b+d+c+f)):
            require(row_value(rows[i], (x,b,c), (y,d,f)) == expected, "endpoint row identity")
    require((weight[9], weight[0], weight[5]) == (3395,679,679), "local row weights")
    require([triangular(len(rows[i])) for i in (9,0,5)] == [3,21,36], "local minima")
    require(budget == 2838 and budget < weight[9], "outer gaps are not forced")
    # x+y=3 and reflection fix x=1 and y=2. The row minima imply 11<=b+d<=12,
    # and their cumulative excess gives 3*(b+d)+c+f<=61, hence c+f<=28.
    shapes = set()
    for b, d in product(range(2,13), range(3,13)):
        if not 11 <= b+d <= 12:
            continue
        for c, f in product(range(b+1,29), range(d+1,29)):
            if 3*(b+d)+c+f > 61:
                continue
            left, right = (0,1,b,c), (0,2,d,f)
            coords = sorted((*left, *(630-q for q in right)))
            differences = [v-u for u,v in combinations(coords,2)]
            if len(set(differences)) == len(differences):
                shapes.add((left,right))
    require(len(shapes) == 4, "unexpected number of end shapes")
    return shapes


@lru_cache(maxsize=None)
def decoded_row(encoded):
    bits = int(encoded, 16)
    require(0 < bits < 1 << len(PAIRS), "invalid subset mask")
    row = [p for k,p in enumerate(PAIRS) if (bits >> k) & 1]
    return row_gaps(row), triangular(len(row))


def verify_exclusion(rows, proof, low, high):
    coverage = [0] * 29
    required = 0
    for index, multiplier in proof:
        require(type(index) is int and 0 <= index < len(rows) and
                type(multiplier) is int and multiplier > 0, "invalid dual")
        gaps, rhs = decoded_row(rows[index])
        coverage = [a + multiplier*b for a,b in zip(coverage,gaps)]
        required += multiplier * rhs
    # Separate consecutive gaps using summation by parts. Find the exact
    # maximum over the strictly ordered integer box by a prefix-max DP.
    coefficient = [a-b for a,b in zip([0]+coverage,coverage+[0])]
    previous = [None] * 631
    for x in range(low[0], high[0]+1):
        previous[x] = coefficient[0]*x
    for index in range(1, 30):
        current = [None] * 631
        best = None
        for x, old in enumerate(previous):
            if low[index] <= x <= high[index] and best is not None:
                current[x] = best + coefficient[index]*x
            if old is not None and (best is None or best < old):
                best = old
        previous = current
    maximum = max((v for v in previous if v is not None), default=None)
    require(maximum is None or maximum < required, "dual permits the alleged excluded box")


def launch(executable, n, diameter, fixed, domains):
    lines = [f"{n} {diameter} {len(fixed)}"]
    lines.extend(f"{i} {x}" for i,x in sorted(fixed.items()))
    lines.extend(f"{i} {lo} {hi}" for i,lo,hi in domains)
    result = subprocess.run([str(executable)], input="\n".join(lines)+"\n",
                            check=True, capture_output=True, text=True)
    outcome, counts = result.stdout.splitlines()
    require(counts.split()[0] == "nodes", "unexpected search diagnostics")
    return outcome, sum(map(int, counts.split()[1:]))


def controls(executable, directory):
    raw = (directory / "golomb-ruler-30-upper-680.yml").read_text()
    record = list(map(int, re.search(r"data: '([0-9 ]+)'", raw)[1].split()))
    require(len(record) == 30 and record[0] == 0 and record[-1] == 680, "record control")
    for marks in ([0,1,4,6], [0,1,4,10,12,17], record):
        n = len(marks)
        require(len({b-a for a,b in combinations(marks,2)}) == triangular(n-1),
                "invalid positive control")
        fixed = {0:0, n-1:marks[-1]}
        domains = [(i,x,x) for i,x in enumerate(marks) if i not in fixed]
        result, _ = launch(executable,n,marks[-1],fixed,domains)
        require(result == "solution " + " ".join(map(str,marks)), "lost positive control")
    # 0+2=1+1, i.e., a collision with a diagonal sum.
    result, _ = launch(executable,4,6,{0:0,3:6},[(1,1,1),(2,2,2)])
    require(result == "exhausted", "missed a repeated distance")
    subprocess.run([str(executable),"--test-updates"], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("research_proof",type=Path,help="the original packet's research-proof directory")
    args = parser.parse_args()
    directory = args.research_proof / "data"
    started = monotonic()
    shapes = recover_shapes(directory)
    seen = set()
    with TemporaryDirectory() as folder:
        exe = Path(folder) / "sidon-search"
        subprocess.run(["c++","-std=c++20","-O3",str(HERE/"sidon_search.cpp"),"-o",str(exe)],check=True)
        controls(exe,directory)
        for case in (1,2,3,0):
            data = json.loads((directory / f"box{case}.json").read_text())
            shape = tuple(tuple(end) for end in data["fixed_ends"])
            require(shape in shapes and shape not in seen, "missing or duplicate shape")
            seen.add(shape)
            left, right = shape
            fixed = dict(enumerate(left))
            fixed.update({29-i:630-v for i,v in enumerate(right)})
            low = [fixed.get(i,0) for i in range(30)]
            high = [fixed.get(i,630) for i in range(30)]
            if "contradiction" in data:
                verify_exclusion(data["rows"],data["contradiction"],low,high)
                print(f"Case {case}: checked direct weighted contradiction.", flush=True)
                continue
            bounds = []
            for i, lo, hi, low_proof, high_proof in data["bounds"]:
                require(i not in fixed and 0 <= i < 30 and 0 < lo <= hi < 630, "invalid interval")
                hi_test = high.copy()
                hi_test[i] = lo-1
                verify_exclusion(data["rows"],low_proof,low,hi_test)
                lo_test = low.copy()
                lo_test[i] = hi+1
                verify_exclusion(data["rows"],high_proof,lo_test,high)
                bounds.append((i,lo,hi))
            require(sorted(i for i,_,_ in bounds) == sorted(set(range(30))-set(fixed)),
                    "missing coordinate interval")
            t = monotonic()
            outcome, nodes = launch(exe,30,630,fixed,bounds)
            require(outcome == "exhausted", f"surviving sum assignment: {outcome}")
            print(f"Case {case}: 44 exact projections, {nodes:,} nodes, exhausted in "
                  f"{monotonic()-t:.3f} s.", flush=True)
    require(seen == shapes, "end-pattern coverage")
    print(f"Independent finite proof passed in {monotonic()-started:.3f} s.")


if __name__ == "__main__":
    main()
