# AB75: Lean files

Questions "does E meet F?" about an unknown subset E of [n], possibly empty, with at most e false answers; the strategy names an element of E or says that E is empty. The statement numbers below are those of the paper `ab75.tex`.

## Files

- `Strategies.lean` (by hand): the game, Lemma 2.1 (disjoint families), Corollary 2.2, Lemma 2.4 (chain lemma), the pair fact (used in Lemma 4.1).
- `Arithmetic.lean` (by hand): Proposition 4.3(a) and the arithmetic step of Theorem F, of Example 4.2 and of the case q = 90.
- `gen/mutate.py`: the mutation tests; the last line of the output is `mutants: 14 not rejected: 0`. No Lean file is generated.

Each file imports Mathlib only and compiles on its own. `V e j`, the sum of C(j,i) over i <= e, is defined in both files with the same text.

## The central definition

The ground type is any type with decidable equality; [n] is `Fin n`. A configuration E is a `Finset`.

- "A query F is answered YES iff F meets E": the pair (F, true) is a mismatch of E iff F and E are disjoint, the pair (F, false) iff they are not. `mism h E` counts the two kinds, as in Section 2.1 of the paper. A history `h` is a list of pairs (query, answer), latest first; the order plays no part in `mism`.
- "E is alive iff mism(E) <= e": `Alive e h E`.
- "Adaptive strategy": `Strat`, a binary decision tree; a leaf carries `some x` ("x is in E") or `none` ("E is empty"), an inner node a query, the subtree after YES and the subtree after NO. `depth` is the largest number of questions on a path. Paths may have different lengths; `Full j` says that all have length j (the padded trees of the proofs).
- "Correct": `Right e h o` says that the output `o` is right for the history `h`: `some x` needs x in E for every alive E, `none` needs every alive E to be empty. `Correct e T h` asks this at every leaf below a node with history `h`; a correct strategy is `Correct e T []`.
- The definition is checked against the game itself: `play E T L` plays T against the set E, with a list L that says which answers are lies, and `correct_iff_play` proves that `Correct e T []` holds iff for every E and every L with at most e lies told the output is true of E.
- "Chain strategy": `ChainStrat T h`, at every leaf the YES-answered queries of the history are totally ordered by inclusion (`ChainHist`).
- "Won Ulam game": `UlamWon e m0 T' h`, at every leaf at most one object b has m0(b) plus its mismatches at most e; the mismatches of b are those of the set {b}. Outputs play no part.

## Strategies.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `correct_iff_play` | Section 2.1, definition | `Correct` is correctness against every set and every pattern of at most e lies |
| `disjoint_not_both_alive_at_leaf` | Lemma 2.1 | two different disjoint sets (one may be empty) are never both alive at a leaf of a correct strategy |
| `alive_leaf_count` | Section 2.1, weight of an object | in a complete tree of depth j, E is alive at exactly V_(e-mism(E))(j) leaves (0 if mism(E) > e) |
| `alive_leaf_count_one` | the same, e = 1 | the counts j+1 (mismatch 0) and 1 (mismatch 1) |
| `disjoint_family_bound` | Lemma 2.1, inequality (7) | at a node of a correct strategy with at most j questions left, the sum of V_(e-mism(E))(j) over a pairwise disjoint family is at most 2^j |
| `disjoint_family_bound_one` | Lemma 2.1, e = 1 | z(j+1) + w <= 2^j |
| `volume_bound` | Corollary 2.2 | a correct strategy with at most q questions has (n+1) V_e(q) <= 2^q |
| `ulam_reduction` | Lemma 2.1 | the Ulam game with one object per member of the family and the same mismatches is won with the same number of questions |
| `ulam_root` | Corollary 2.2 | the same at the root, for the n+1 objects "empty set, singletons" |
| `chain_lemma` | Lemma 2.4 | if the YES-answered queries form a chain, every nonempty E contains y with mism({y}) <= mism(E) |
| `chain_at_node` | Lemma 2.4 | every node of a chain strategy has a chain history, so `chain_lemma` applies at every node |
| `chain_leaf_iff` | Lemma 2.4 | at a chain history some output is right iff at most one of the objects "empty set, singletons" is alive |
| `chain_strategy_iff` | Lemma 2.4 | the leaves of a chain strategy can be labelled correctly iff at every leaf at most one of these objects is alive |
| `pair_fact` | proof of Lemma 4.1, joined pairs | history (F1 YES, F2 YES), u in F1 only, v in F2 only: mism({u,v}) = 0, mism({u}) = mism({v}) = 1 |
| `majority_correct`, `majority_not_two` | control | n = 1: three times the same question and majority is correct for one lie, with equality in the volume bound, and not for two |

`disjoint_family_bound` takes a finite set of sets, so the empty set occurs at most once; members that are not alive have weight 0. In `ulam_reduction` the family is indexed and the index map is assumed injective, which says the same.

## Arithmetic.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `V2_formula` | Section 1, V(q) | 2 V_2(q) = 2 + 2q + q(q-1) |
| `V2_identity` | Proposition 4.3(a) | 8 V_2(q) = (2q+1)^2 + 7 for every natural q |
| `V2_ninety` | Section 4, the case q = 90 | V_2(90) = 4096 = 2^12 |
| `V3_twentythree` | Theorem F, Proposition 4.3(b) | V_3(23) = 2048 = 2^11 |
| `V2_power_of_two` | Proposition 4.3(a) | V_2(q) = 2^r iff (q,r) is (0,0), (1,1), (2,2), (5,4) or (90,12); hypothesis `RamanujanNagell` |
| `V2_power_of_two_set` | Proposition 4.3(a) | V_2(q) is a power of two iff q is in {0, 1, 2, 5, 90}; hypothesis `RamanujanNagell` |
| `ramanujanNagell_solutions` | check of the hypothesis | the listed pairs are solutions |
| `golay_no_split` | Theorem F | no integer s1 has (4 s1 - 4096) * 19 = 4096 * 3 |
| `ninety_no_split` | Section 4, the case q = 90 | no integer s1 has (4 s1 - 2^78) * 87 = 2^78 * 2 |
| `hamming_no_split` | Example 4.2 | k >= 3, q = 2^k - 1, m = 2^(q-k): no integer s1 has (4 s1 - m)(q-2) = m |
| `golay_control` | control | with 1 or 3 in place of 19 the equation has a solution |

The three no-split theorems hold for every integer s1; the range 0 <= s1 <= m/2 is not needed.

## Hypotheses that stand for unformalized steps

- `RamanujanNagell`, in `V2_power_of_two` and `V2_power_of_two_set`: for an integer x and a natural number k, x^2 + 7 = 2^k iff (|x|, k) is (1,3), (3,4), (5,5), (11,7) or (181,15). Cited theorem (Nagell, entry [Na61] of the paper). Only the direction from left to right is open; the other one is `ramanujanNagell_solutions`.

## Not formalized

- The chain game of Section 2.2: the integer game on the classes (number of NO-answered queries hit, number of YES-answered queries missed).
- Theorem F: the step from the equation to A_3(4095) >= 24 (Lemma 4.1 and Theorem E), the Golay code, the upper bound.
- Proposition 4.3(b): the scan 2 <= e <= 40, q <= 3000.
- The number A_e(n) itself is not defined; `volume_bound` and `ulam_root` speak of strategies of a given depth.
- All other statements of the paper.

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy this folder to `R/ab75` of a Lake project with these versions; from the root of that project: `lake env lean R/ab75/Strategies.lean` and `lake env lean R/ab75/Arithmetic.lean`. Each must end with exit status 0, no error, and axioms among propext, Classical.choice, Quot.sound. Run times on a laptop: about half a minute each. Mutation tests: `python R/ab75/gen/mutate.py` from the same root, about 10 minutes.
