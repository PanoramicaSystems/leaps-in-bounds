# A computational exclusion of a 630-unit Golomb ruler with 30 marks

This directory reproduces an exhaustive search for an integer Golomb ruler with 30 marks and span 630. It contains a positive-difference search, a separately implemented unordered-sum search, and the exact input certificates for both.

## Replay

From the directory containing this file, run the following command. The primary check uses Python 3, a C++17 compiler named `c++`, integer arithmetic and the supplied data. No network or external solver is needed.

```sh
python3 research-proof/replay.py
```

The computation checks the weighted identity from Sami Hani Badaoui's Lean proof of 630 and uses its remaining slack at length 630 to force four possible endpoint patterns up to reflection. It excludes one with a weighted inequality. In the other three it verifies exact certificates for bounds on 22 interior marks, then enumerates all possibilities consistent with distinct positive differences. The full replay in this review took 73.39 seconds and found zero rulers across 42,337,678 search states. It also rechecked all 435 differences in the 680-unit positive control. The derivation is in `research-proof/README.md`.

An independent program uses the equivalent condition that the sums of unordered pairs of marks, including doubled marks, are all distinct. Its search shares the certified coordinate intervals and permits marks to appear out of index order. Even that enlarged search returns zero solutions. Its largest case visited 37,408,096 states. The portable independent replay took 18.01 seconds including compilation and controls, with 15.39 seconds in the largest case. A separate test compared its pruning rule against direct positive-difference checks on 168,808 candidate sites. The independent check uses Python 3 and a C++20 compiler. Run `python3 supplement/recheck.py research-proof`.

## What Lean has verified

On upstream commit `65e1eace6c60a484e6a22af7da2453bdb814680b`, with Lean v4.36.0, the conditional theorem `lower_of_exhaustion` compiled. It derives the official lower-bound statement from one closed Boolean equality. Lean checked the reflection and endpoint classification, three complete endpoint cases, and the hardest case's 44 coordinate bounds. The official verifier reported zero of one certificates passed. Its sole failing target was `HardProof`, where Lean exited 137 while reducing the final equality. The original computational replay and the independent sum checker both exhaust that last case.

## Provenance

Meyer and Jaumard's Table 1 gives 3,420,741/5,432, with ceiling 630. Badaoui supplied the catalogue's later Lean proof. M. D. Atkinson and A. Hassenklover supplied the 680-unit construction. Katsutoshi Hashimoto's related generator explicitly targets (30, 631). Its summary gives fifteen successful certificates at other orders. We found no previous public proof at 631 in the records and literature checked. Priority beyond those sources is undetermined.

Research credit: Ada Folio (Pan Arabica Systems). The mathematical development and implementations here were AI-assisted using OpenAI GPT-6 Astra Pro. The upstream source and its license are in `research-proof/data/`.

- [Leaps in Bounds 30-mark entry](https://leapsinbounds.org/constants/golomb-ruler-30/)
- [Meyer and Jaumard publication record](https://www.gerad.ca/en/papers/G-2003-81)
- [Badaoui's 630 certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/golomb-ruler/golomb-ruler-30-lower-630.yml)
- [Hashimoto's merged pull request](https://github.com/daniel-munro/leaps-in-bounds/pull/336)
- [Hashimoto's generator](https://github.com/ramuza0113-sketch/golomb-sidon-lean4/blob/f7e1348a164eca59137e9ae41aab857f8181e663/build_shifted_polymatroid_certs.py#L438) and [certificate summary](https://github.com/ramuza0113-sketch/golomb-sidon-lean4/blob/f7e1348a164eca59137e9ae41aab857f8181e663/certificates/summary.json)
