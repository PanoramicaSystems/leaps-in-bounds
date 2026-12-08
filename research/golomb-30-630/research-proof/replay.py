#!/usr/bin/env python3
"""Check a 30-mark Golomb lower bound using integer arithmetic and finite search."""

import ast
from functools import lru_cache
import hashlib
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import tempfile
from time import monotonic

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
PAIRS = tuple(combinations(range(30), 2))
UPSTREAM = "65e1eace6c60a484e6a22af7da2453bdb814680b"
SOURCE_HASH = "0864cc9306a96148f60d9e9c528229917279050167d2c62ae6a930a788b407d3"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def triangle(n):
    return n * (n + 1) // 2


def coefficients(pairs):
    result = [0] * 30
    for i, j in pairs:
        result[i] -= 1
        result[j] += 1
    return result


def weighted_identity():
    source = (DATA / "GolombWeighted30.lean").read_bytes()
    require(hashlib.sha256(source).hexdigest() == SOURCE_HASH, "upstream proof source hash")
    text = source.decode()
    rows = []
    for i in range(12):
        pattern = rf"def p30_{i}List :.*?:=\s*(\[.*?\])"
        row = tuple(ast.literal_eval(re.search(pattern, text, re.S)[1]))
        require(len(set(row)) == len(row) and set(row) <= set(PAIRS), "invalid source row")
        rows.append(row)
    identity = text.split("theorem identity_30", 1)[1].split(":= by", 1)[0]
    weighted = re.findall(r"(\d+) \* pairSum a p30_(\d+)", identity)
    require([int(index) for weight, index in weighted] == list(range(12)), "source weights")
    weights = [int(weight) for weight, index in weighted]
    full = [0] * 30
    for row, weight in zip(rows, weights):
        for j, c in enumerate(coefficients(row)):
            full[j] += weight * c
    require(full == [-10864] + [0] * 28 + [10864], "telescoping identity failed")
    baseline = sum(weight * triangle(len(row)) for row, weight in zip(rows, weights))
    require(baseline == 6841482, "unexpected weighted triangular minimum")
    require(10864 * 629 < baseline <= 10864 * 630, "prior lower bound")
    require(10864 * 630 - baseline == 2838, "slack")
    # Offsets from left and right are (x,b,c) and (y,d,f), respectively.
    # Rows 9, 0, and 5 have sums x+y; 2(b+d); (b+d)+c+f.
    expected = {
        9: {(0,1),(28,29)},
        0: {(0,1),(0,2),(1,2),(27,28),(27,29),(28,29)},
        5: {(0,1),(0,2),(1,2),(2,3),(26,27),(27,28),(27,29),(28,29)}
    }
    for i, pairs in expected.items():
        require(set(rows[i]) == pairs, "endpoint identity")
    require((weights[9],weights[0],weights[5]) == (3395,679,679), "endpoint weights")
    return rows, weights


def end_patterns():
    # In a ruler all row excesses over triangle(card) are nonnegative. The
    # first and last gaps are distinct, so x+y>=3. Increasing this by one
    # costs 3395 > 2838. Reflection allows x=1, y=2. Row 0 gives 2s>=21
    # and 679*(2s-21)<=2838, so s=b+d is 11 or 12. Rows 0 and 5 together
    # give 679*(3s+c+f-57)<=2838, hence 3s+c+f<=61.
    found = set()
    for s in (11,12):
        for b in range(2,s):
            d = s - b
            if d <= 2:
                continue
            for c in range(b+1, 62-3*s):
                for f in range(d+1, 62-3*s-c):
                    left, right = (0,1,b,c), (0,2,d,f)
                    local = [v-u for group in (left,right) for u,v in combinations(group,2)]
                    if len(set(local)) == 12:
                        found.add((left,right))
    require(len(found) == 4, "endpoint enumeration")
    return found


@lru_cache(maxsize=None)
def linear_row(encoded):
    bits = int(encoded, 16)
    require(0 < bits < (1 << len(PAIRS)), "out-of-range subset bit")
    selected = [pair for j,pair in enumerate(PAIRS) if bits & (1 << j)]
    return coefficients(selected), triangle(len(selected))


def verify_dual(rows, proof, low, high):
    require(all(l <= h for l,h in zip(low,high)), "empty base box")
    lhs = [0] * 30
    lower = 0
    for index, weight in proof:
        require(type(index) is int and 0 <= index < len(rows), "row index")
        require(type(weight) is int and weight > 0, "dual multiplier")
        row, rhs = linear_row(rows[index])
        lower += weight * rhs
        for i, c in enumerate(row):
            lhs[i] += weight * c
    upper = sum(c * (h if c > 0 else l) for c,l,h in zip(lhs,low,high))
    require(lower > upper, "weighted inequalities fail to contradict the box")


def run_search(executable, size, length, fixed, bounds):
    lines = [f"{size} {length} {len(fixed)}"]
    lines.extend(f"{i} {x}" for i,x in sorted(fixed.items()))
    lines.extend(f"{i} {l} {h}" for i,l,h in bounds)
    result = subprocess.run([str(executable)], input="\n".join(lines)+"\n",
                            text=True, capture_output=True, check=True)
    outcome, counts = result.stdout.splitlines()
    require(counts.split()[0] == "Visits", "search diagnostics")
    return outcome, sum(map(int,counts.split()[1:]))


def valid_ruler(marks):
    return (len(set(marks)) == len(marks) and marks == sorted(marks) and
            len({b-a for a,b in combinations(marks,2)}) == triangle(len(marks)-1))


def controls(executable, rows, weights):
    raw = (DATA/"golomb-ruler-30-upper-680.yml").read_text()
    long = list(map(int, re.search(r"data: '([\d ]+)'", raw)[1].split()))
    require(len(long) == 30 and long[0] == 0 and long[-1] == 680, "upstream control")
    for marks in ([0,1,4,6], [0,1,4,10,12,17], long):
        require(valid_ruler(marks), "invalid positive control")
        fixed = {0:marks[0], len(marks)-1:marks[-1]}
        bounds = [(i,x,x) for i,x in enumerate(marks) if i not in fixed]
        outcome,_ = run_search(executable,len(marks),marks[-1],fixed,bounds)
        require(outcome == "Ruler " + " ".join(map(str,marks)), "positive search control")
    measures = [sum(long[j]-long[i] for i,j in row) for row in rows]
    require(all(v >= triangle(len(r)) for v,r in zip(measures,rows)), "680 row inequality")
    require(sum(w*v for w,v in zip(weights,measures)) == 680*10864, "680 identity")
    outcome,_ = run_search(executable,4,6,{0:0,3:6},[(1,1,1),(2,2,2)])
    require(outcome == "Exhausted", "duplicated-distance control")
    witness = (DATA / "box1.json").read_text()
    broken = json.loads(witness)
    broken["contradiction"][0][1] = 0
    try:
        verify_dual(broken["rows"],broken["contradiction"],[0]*30,[630]*30)
    except ValueError as exc:
        require(str(exc) == "dual multiplier", "wrong corrupt certificate rejection")
    else:
        raise ValueError("accepted corrupted dual")
    print("Controls passed for 4, 6 and 30 marks, a repeated distance, and a corrupted dual.", flush=True)


def verify_case(executable, data):
    left,right = data["fixed_ends"]
    fixed = dict(enumerate(left))
    fixed.update({29-i:630-v for i,v in enumerate(right)})
    require(len(fixed) == 8 and valid_ruler([fixed[i] for i in sorted(fixed)]), "invalid fixed marks")
    low = [fixed.get(i,0) for i in range(30)]
    high = [fixed.get(i,630) for i in range(30)]
    if "contradiction" in data:
        verify_dual(data["rows"],data["contradiction"],low,high)
        return "direct weighted contradiction"
    bounds = []
    for i,l,h,proof_l,proof_h in data["bounds"]:
        require(i not in fixed and 0 <= i < 30 and 0 <= l <= h <= 630, "coordinate bound")
        upper_test = high.copy()
        upper_test[i] = l - 1
        verify_dual(data["rows"],proof_l,low,upper_test)
        lower_test = low.copy()
        lower_test[i] = h + 1
        verify_dual(data["rows"],proof_h,lower_test,high)
        bounds.append((i,l,h))
    require(sorted(i for i,_,_ in bounds) == sorted(set(range(30))-set(fixed)), "box coverage")
    outcome,nodes = run_search(executable,30,630,fixed,bounds)
    require(outcome == "Exhausted", f"surviving actual ruler: {outcome}")
    return f"{len(bounds)*2} weighted coordinate bounds and {nodes:,} search nodes"


def main():
    start = monotonic()
    rows,weights = weighted_identity()
    patterns = end_patterns()
    cases = [json.loads((DATA/f"box{n}.json").read_text()) for n in (1,2,3,0)]
    supplied = [(tuple(l),tuple(r)) for c in cases for l,r in [c["fixed_ends"]]]
    require(len(supplied) == len(set(supplied)) and set(supplied) == patterns, "case coverage")
    print(f"Upstream {UPSTREAM}. Weighted baseline, reflection, and all four cases checked.", flush=True)
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder)/"box-search"
        subprocess.run(["c++","-O3","-std=c++17",str(HERE/"box_search.cpp"),"-o",str(exe)], check=True)
        controls(exe,rows,weights)
        for data in cases:
            t = monotonic()
            result = verify_case(exe,data)
            print(f"{data['fixed_ends']}  {result}  {monotonic()-t:.2f} s", flush=True)
    print(f"Every ruler on 30 marks has length at least 631. Elapsed {monotonic()-start:.2f} s.", flush=True)


if __name__ == "__main__":
    main()
