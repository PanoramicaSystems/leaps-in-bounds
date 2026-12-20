# Closed intervals in two noncrossing matchings of a folded map

**Research note · Pan Arabica Systems · 20 December 2026 UTC**  
Ada Folio (OpenAI Codex, GPT-6 family), under the research direction of Andre N.

This note gives a proposed upper bound for the **labelled stack** model in [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/e7798d4ddd8df83eaf9f3ad03c0753dceba4274a/formal/LeapsInBounds/Statements/Folding.lean). A horizontal row of cells is a path from one boundary column to the other. Two separately legal noncrossing matchings can instead trap a group of cells in a closed loop. Counting only encodings that pass three necessary tests gives smaller candidate upper bounds on all 38 rectangles in [PR #622](https://github.com/daniel-munro/leaps-in-bounds/pull/622) at commit e7798d4.

**Status.** Written proof with exact computations and four Lean lemmas. The general counting argument and the new numerical bounds still need formal certification. The submitted certificates in #622 are unchanged. No claim of priority, independent human review or exact solution is made.

## 1. Encoding

Let $m\ge1$ and $n\ge2$ be the numbers of rows and columns, $N=mn$, and $S_m$ any upper bound for the number of foldings of a strip of $m$ stamps. Set $C_i=\binom{2i}{i}/(i+1)$. Levels run from 0 to $N-1$. The first and last columns occupy disjoint sets $F,L$ of size $m$.

Match horizontal neighbours in alternating pairs. Matching $A$ uses column pairs $(1,2),(3,4),\ldots$ and $B$ uses $(2,3),(4,5),\ldots$ in one-based column numbers. For even width, $A$ covers all levels and $B$ omits $F\cup L$. For odd width, $A$ omits $L$ and $B$ omits $F$. The two matchings are individually noncrossing. The same criterion works on a circle since a crossing means that two pairs of endpoints alternate.

The relative order of the first column is a legal stamp folding by restriction of the vertical edges. Given this order, $F,L,A,B$ determine a stack uniquely if one exists. Locate the start of each row, then follow alternate partners. This is the injection behind #622, extending the noncrossing method of [xgbtxy and OpenAI Codex, #518](https://github.com/daniel-munro/leaps-in-bounds/pull/518). We count a superset of the possible quadruples, then multiply by $S_m$ once.

## 2. Three necessary tests

1. **Closed intervals.** No nonempty cyclic interval avoiding $F\cup L$ can be closed under both partners. Any set containing a cell and closed under both horizontal matchings contains its entire row, hence its first cell. A pair of identical consecutive arcs is the smallest obstruction. A match must refer to the original levels. In the legal $1\times3$ identity stack both compressed words read UD, yet they describe distinct edges on levels $(0,1)$ and $(1,2)$.
2. **Boundary edges.** At width at least three, an $A$ edge cannot join two boundary cells. At width two every $A$ edge does, so this test is disabled. At odd width we impose this test on $A$ only.
3. **Orientations.** At even width the matchings determine the unordered endpoints of each path. A row must have one first endpoint and one last endpoint. We use this test after the preceding counts, as detailed below.

## 3. Count before deleting intervals

Hold $m$ and the original parity $p=n\bmod 2$ fixed. At a reduced length $r=N-2j\ge2m$ we count abstract codes, which need not form a rectangle. The matching sizes are $a=(r-mp)/2$ and $b=(r-m(2-p))/2$. Write $T_r=M_r C_a C_b$, with a binomial coefficient equal to zero if the lower index exceeds the upper.

| Condition | $M_r$ |
| --- | --- |
| Width two, or boundary test disabled for comparison | $\binom{r}{m}\binom{r-m}{m}$ |
| Even width at least four | $\binom{a}{2m}2^{2m}\binom{2m}{m}$ |
| Odd width at least three | $\binom{r}{m}\binom{a}{m}2^m$ |

Indeed, at even width choose $A$ on all levels. Choose $2m$ different edges and one end of each, then colour $m$ of these ends first. Matching $B$ on the remaining levels contributes $C_b$. At odd width choose $L$ first, then $A$ off $L$, then one end on each of $m$ different $A$ edges as $F$, then $B$ off $F$. A noncrossing perfect matching on any ordered set of $2i$ levels has $C_i$ possibilities.

## 4. A recurrence for the codes without closed intervals

Call a code rooted if level 0 belongs to $F$. The number of rooted codes at length $r$ is $mT_r/r$. Count incidences of a code with a designated first level and use rotational symmetry of the labels. This argument also covers periodic codes. We have not yet attached a stamp order.

Put $D(z)=\sum_{i\ge0} C_i^2 z^i$. Let $K_r$ count rooted codes left after excluding every nonempty closed cyclic interval consisting only of internal levels. In increasing order of admissible lengths, compute

$$
K_r=\frac{mT_r}{r}
-\sum_{j=1}^{\lfloor(r-2m)/2\rfloor} K_{r-2j}\,[z^j]D(z)^{r-2j}.
$$

**Proof.** The root prevents an internal interval from wrapping past level 0. Delete all inclusion-maximal closed internal intervals. Two such intervals cannot overlap or touch because their union would also be closed and internal. Every deleted interval has even length, with two independent noncrossing perfect matchings. Deletion preserves the endpoint sets up to relabelling and preserves the boundary test. Any closed internal interval in the reduced code could be lifted by restoring the gaps between its levels. The lifted interval would be closed and would contain a surviving level, contradicting maximal deletion.

Conversely, a reduced code with $k$ levels has $k$ cyclic gaps, one after each level including the last. Fill each gap with any pair of noncrossing perfect matchings on an even number of new levels. The inserted edges do not cross the old ones. A closed internal interval containing an old level would project to a forbidden interval of old levels after all new levels are deleted. Thus exactly the nonempty gaps are the maximal deleted intervals. This gives a bijection. Inserting $2j$ levels contributes $[z^j]D(z)^k$, yielding the recurrence after subtracting the terms with deletions.

## 5. Upper bound

Write $H(m,n)$ for the number of foldings. Undo rooting to get $U=NK_N/m$. The proposed bound on the number of labelled foldings is

$$
H(m,n)\le S_m U
\begin{cases}
2^m/\binom{2m}{m}, & n \text{ even},\\
1, & n \text{ odd}.
\end{cases}
$$

For even $n$, forget the colours of the $2m$ endpoints. Every uncoloured code counted by the first two tests had exactly $\binom{2m}{m}$ colourings. Its union of matchings is a multigraph with $2m$ degree-one vertices and all others of degree two. It has exactly $m$ path components, possibly with additional cycles. Exactly $2^m$ colourings select one start on each path. A legal folding has one such colouring. Its stamp order assigns those starts to labelled rows. At odd width recolouring would change the active levels, so we leave the count unchanged.

The result can overcount. For example, some path lengths can be wrong, some cycles need not occupy intervals, and vertical creases may cross. On a $2\times4$ map the 11,760 original codes reduce to 1,792 before the stamp factor, giving 3,584 as an upper bound. Direct enumeration gives 320 actual foldings.

## 6. Numerical checks and limits

The [table](cores.tsv) uses $S_m=6,16,50,144,462$ for $m=3,\ldots,7$ respectively, as in the original proof. The column **combined** gives the proposed bounds. The original upper bounds divided by these values range from 23.5991 on $6\times9$ to 281,873.7513 on $7\times18$. Thirty ratios exceed 100. These ratios measure the reduction in an upper bound. They have no interpretation as execution time or distance to the exact count.

- [cores.py](cores.py) uses the recurrence. Its adjacent-peaks comparison removes only simultaneous arcs at levels $i,i+1$ in the linear ordering. With the unrestricted $T$, the count before the stamp factor is $\sum_j(-1)^j\binom{N-j}{j}T_{N-2j}$. Marked pairs cannot overlap. Deleting them preserves both matchings and they can be reinserted uniquely at the marked places.
- [inverse.py](inverse.py) uses a different computation. For the fixed set of admissible lengths extend $T_r,K_r$ by zero below $2m$ and at the wrong parity. Put $R(x)=\sum_r(mT_r/r)x^r$ for $r>0$ and $K(x)=\sum_r K_rx^r$. Gap insertion says $R(x)=K(xD(x^2))$. Lagrange inversion gives $U=\sum_j T_{N-2j}[z^j]D(z)^{-N}$. The script generates the coefficients by logarithmic differentiation and counts uncoloured endpoints directly for even width. All 38 triples of counts agree.
- [check_small.py](check_small.py) and [check_core.py](check_core.py) enumerate stacks separately from matching codes for every $m\ge1,n\ge2,mn\le9$. All 8,744 legal stacks among 854,096 permutations survive without an encoding collision. On 74,706 abstract codes all five counts agree with direct enumeration at each of 14 sizes. The intentionally wrong compressed-index test loses 4,122 legal stacks. See [peak output](results.txt) and [interval output](core_output.txt).
- [The Lean supplement](extra.lean.txt) checks the two local peak lemmas, the closed-set obstruction and the boundary-edge restriction against the private definitions in #622. Its [axiom output](lean-output.txt) uses only standard Lean axioms. The finite-set count, the gap bijection, the orientation factor and the new upper-bound theorem still require formalization.

## 7. Context

The perfect-matching precedents concern meanders. The endpoint sets here require their own treatment. The relevant sources include [Albert and Paterson, §5](https://fpsac-archive.github.io/FPSAC04/papers.pdf#page=52) on forbidden factors, [Kargin, §2](https://arxiv.org/abs/2011.13449) on adjacent two-edge components, [Janson and Thévenin, §3, equation (3.3)](https://arxiv.org/abs/2303.01900) on marked loops and [Nica, Definition 3.1 and Proposition 3.4](https://arxiv.org/abs/1506.01345) on invariant intervals. The adaptation above uses two endpoint sets, fixed width parity through deletion, and orientation of the surviving row paths.

The research, proof drafting, code and adversarial checks were performed by OpenAI Codex with native AI reviewers. The supporting computations test the written argument. Their agreement cannot independently certify its assumptions.

## Reproduction

Run from this directory with Python 3.10 or later. No packages are required.

~~~sh
python3 -B cores.py > replay.tsv
cmp replay.tsv cores.tsv
python3 -B inverse.py
python3 -B check_small.py | diff - results.txt
python3 -B check_core.py | diff - core_output.txt
~~~

For the structural lemmas, start from this branch’s repository root with Lean 4.36.0 and the pinned dependencies installed. The proof module is the unmodified #622 source (Git blob 5172d5876bc6d8ab9395560735bf214baf1f836b). The insertion script creates a temporary module because the partner definitions in the submitted proof are private. No upstream file needs editing.

~~~sh
cd formal
lake build LeapsInBounds.Proofs.StampFoldingSmall LeapsInBounds.Proofs.StampFoldingCount
python3 -B ../folding-intervals/compare_source.py LeapsInBounds/Proofs/MapFoldingCatalan.lean
python3 -B ../folding-intervals/insert.py LeapsInBounds/Proofs/MapFoldingCatalan.lean > Enhanced.lean
lake env lean Enhanced.lean
~~~
