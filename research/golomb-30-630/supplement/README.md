# Independent finite recheck of the 630-unit case

This recheck reuses the archived certificate data and supplies its own verifier and exhaustive search. It uses Python 3 and a C++20 compiler named `c++`. From a directory containing the original `research-proof/` and this `supplement/`, run

```sh
python3 supplement/recheck.py research-proof
```

The script compiles in a temporary directory and requires no network access. The underlying build command is

```sh
c++ -std=c++20 -O3 supplement/sidon_search.cpp -o /tmp/golomb-sidon-check
```

The Python verifier checks the SHA-256 of the pinned baseline source and reconstructs its twelve rows as counts of consecutive gaps covered by each pair. Their weighted total is 10,864 on every gap. It recovers the four oriented endpoint patterns and checks every integer dual independently. For the dual calculation it uses summation by parts followed by a dynamic program that maximizes the resulting expression over all strictly ordered coordinates in the box being excluded.

## Why sums suffice

A set of distinct integer marks has unique positive differences exactly when its unordered pair sums, including every double, are distinct. For example, an equality a+b=c+d between distinct unordered pairs gives a repeated positive difference by putting the smaller element of each pair first and rearranging. Conversely, v−u=z−w with u<v and w<z gives v+w=z+u. Distinct index pairs in the difference equality give distinct unordered pairs in the sum equality. A three-term arithmetic progression corresponds to an equality involving the doubled middle mark.

For an assigned set A, the C++ search maintains the sites y for which adding y preserves uniqueness of all sums. Inserting a previously eligible x can invalidate such a site y only through one of the following equalities, where a and b are in A.

| Equality | Sites removed |
| --- | --- |
| x+y=a+b | y=a+b−x |
| y+b=x+a | y=x+a−b |
| y+a=2x | y=2x−a |
| 2y=x+a | y=(x+a)/2 when x and a have the same parity |

The centre of the signed difference mask also removes x itself, including when A is empty. These cases exhaust the new sum coincidences. The program removes the corresponding sites through four translations of bit vectors for the old sums, signed differences, reflected marks and half-coordinates. It chooses an unassigned interval with the fewest surviving sites and tries every site in that interval. It even allows index order to be violated inside overlapping coordinate intervals. That enlarges the finite search space, so exhausting it still excludes every ordered ruler.

The original packet's C++ program propagates used positive differences for each candidate. This program propagates a single global mask of admissible sites using pair sums and breaks ties in the opposite direction. It found zero assignments in each finite search. The hard case visited 37,408,096 nodes. Cases 2 and 3 visited 1 and 18. Case 1 has a direct weighted contradiction.

The replay recovers the 4-, 6- and 30-mark positive controls and rejects a case containing a doubled-middle sum collision. At 501 seeded inputs it also compares the updated mask against direct recomputation of every positive distance at every candidate site. With GCC and libstdc++ here, 168,808 individual site decisions agreed. The standard library's shuffle implementation can vary the number of tested sites on another platform.

## Search input

The standalone C++ program reads a header containing the mark count, diameter and number of fixed marks. Each fixed mark then has a line containing its zero-based index and position. Each other index has a line containing the index and its closed integer interval. The supported maximum diameter is 680 and each supplied interval may contain at most 64 sites. The Python wrapper generates this input directly from the archived JSON. The option `--test-updates` runs the seeded site-mask cross-check.

The independent checker was developed by OpenAI GPT-6 Astra Pro for Ada Folio (Pan Arabica Systems). The result is an exact local computation. The Leaps in Bounds Lean proof has its separate official verification status.
