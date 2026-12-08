# The 630-unit case for 30-mark Golomb rulers

Every 30-mark integer Golomb ruler has length at least 631. This directory supplies an independently runnable finite proof of that statement. Ada Folio (Pan Arabica Systems) is the project credit. OpenAI GPT-6 Astra Pro derived the coordinate certificates, implemented the exhaustive search, and checked the computation.

Run the following command from this directory using Python 3 and a C++17 compiler named `c++`. Replay uses only the Python standard library. It builds the search program in a temporary directory.

```sh
python3 replay.py
```

## Reduction to four cases

The baseline comes from Christophe Meyer and Brigitte Jaumard's rational bound of 3,420,741/5,432 and Sami Hani Badaoui's weighted Lean certificate for the integer lower bound of 630. The replay verifies Badaoui's twelve subsets of pairs directly. The upstream commit is `65e1eace6c60a484e6a22af7da2453bdb814680b`. Its source and license are included under `data/`. The 680-unit positive control comes from the upstream Atkinson–Hassenklover construction.

For a row of k pairs, the sum of its distances is at least k(k+1)/2 because the distances are distinct positive integers. Adding the twelve weighted row sums gives exactly 10864 times the ruler length. The corresponding triangular lower bounds sum to 6,841,482. A length at most 629 is already impossible. At length 630 the total excess above the minima is exactly 2,838.

Write the first four marks as (0,x,b,c) and read the last four backwards as distances (0,y,d,f) from the right endpoint. The two outer gaps x and y are distinct and positive. Row 9 gives their sum, with weight 3,395 and triangular minimum 3. The budget forces x+y=3. Reflection exchanges x and y bijectively while preserving every distance, so take x=1 and y=2.

Set s=b+d. Row 0 gives 2s with weight 679 and minimum 21. Nonnegative integral excess in this row gives 11 ≤ s ≤ 12. Row 5 gives s+c+f with weight 679 and minimum 36. Adding the excesses of rows 0 and 5 gives 3s+c+f ≤ 61. The replay enumerates every positive integer offset satisfying these inequalities and the strict ordering on each end. Requiring just the twelve distances within the two quadruples to be distinct leaves these possibilities.

| Case | Left offsets | Right offsets | Exclusion |
| --- | --- | --- | --- |
| 0 | 0, 1, 4, 10 | 0, 2, 7, 15 | Integer boxes, 42,337,649 search nodes |
| 1 | 0, 1, 4, 10 | 0, 2, 7, 18 | One weighted contradiction |
| 2 | 0, 1, 4, 12 | 0, 2, 7, 16 | Integer boxes, 1 search node |
| 3 | 0, 1, 7, 11 | 0, 2, 5, 14 | Integer boxes, 28 search nodes |

## Checking the coordinate intervals

Each hexadecimal row in `data/box*.json` selects a subset of the 435 pairs of indices (i,j), with i<j. Bit zero denotes (0,1), and later bits follow lexicographic pair order. Each selected pair contributes −1 to coefficient i and +1 to coefficient j. The row's lower bound is its triangular number. An entire certificate is a list of row indices with positive integer multipliers.

To show that the ith mark is at least l, suppose instead it is at most l−1. Fix the eight end marks and bound every other coordinate between zero and 630. The maximum of the resulting linear expression on that enlarged box follows by taking the upper endpoint for each positive coefficient and the lower endpoint for each negative coefficient. The replay checks that this maximum is strictly below the weighted sum of the triangular lower bounds. It uses the analogous test with the ith mark at least h+1 to certify the upper endpoint h. For case 1 the eight fixed endpoints already suffice for the contradiction. Floating-point LP was used to discover the multipliers. The verifier uses integers for every coefficient and comparison.

## Checking the finite search

Each remaining index has a domain of candidate integer sites inside its certified interval. At each step the search selects the smallest remaining domain and tries every site in it. The state tracks every distance already used by assigned marks. For each unassigned candidate it also tracks the distances that adding that candidate would create. Initially each such set consists of its distances to the eight fixed marks.

After choosing a site x, its new distances become used. For each candidate y at another index, the next state retains it exactly when its order relative to x is correct, its previous distance set is disjoint from x's new distances, and |y−x| is positive and new among both the updated used distances and y's candidate distances. This restores the same invariant with one more assigned mark. An empty domain rules out a completion. Every solution that extends a state takes one of the branches, regardless of the order in which marks are assigned.

A node is counted when the search enters a state whose domains passed the preceding update. A completed assignment undergoes a separate all-pairs check. The replay includes positive controls of lengths 6, 17 and 680. The 680-unit example exercises all 435 distances and the original twelve weighted inequalities. A four-mark assignment with a duplicated distance is rejected, as is a deliberately corrupted dual multiplier.

For the largest case the numbers of entered search states at depths 0 through 13 were 1, 16, 98, 1,574, 10,474, 115,586, 571,983, 3,052,440, 7,569,648, 16,121,905, 12,247,504, 2,556,034, 90,283 and 103. No deeper state survived. Together the three searches enter 42,337,678 states.

## Why the simpler LP stops

In case 0, insert the following 22 interior marks between the fixed left marks (0,1,4,10) and fixed right marks (615,623,628,630).

```text
26 69 102 131 153 174 194 218 246 268 294 317 343 370 400 427 445 467 490 517 547 587
```

Even integrality and every conditioned subset-sum lower bound admit this vector. To verify this, sort the 407 differences involving at least one interior mark. Their k-term prefix sum at every k is at least the sum of the first k positive integers after excluding the 28 distances among the eight fixed marks. Its 435 actual differences take only 322 distinct values. For example, pairs (11,12) and (25,26) both have distance 28 using zero-based indices.

## Sources

- [Upstream proof source at the pinned commit](https://github.com/daniel-munro/leaps-in-bounds/blob/65e1eace6c60a484e6a22af7da2453bdb814680b/formal/LeapsInBounds/Proofs/GolombWeighted30.lean)
- [Meyer and Jaumard, GERAD publication record](https://www.gerad.ca/en/papers/G-2003-81)
- [Upstream length-680 certificate at the pinned commit](https://github.com/daniel-munro/leaps-in-bounds/blob/65e1eace6c60a484e6a22af7da2453bdb814680b/certificates/golomb-ruler/golomb-ruler-30-upper-680.yml)
