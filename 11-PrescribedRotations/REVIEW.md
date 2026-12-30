# Companion proof review

The exact path and band results in the companion papers do not require the asymptotic realization theorem. Numbering below refers to the current manuscript.

## Results and evidence

| Result | Evidence and limits |
|---|---|
| Theorems 1–3, prescribed one-bit cycles and count | Written proofs for sufficiently large odd n. No explicit threshold. These results invoke the counting consequence of a recent preprint by Emma Vine. |
| Theorem 4, raw connectivity | BandFault.robustCore in BandConnect.lean. A full orbit fault removes all its rotations. The result gives connectivity on raw words after 2k < m and hence on the quotient. It is not a Hamiltonicity assertion. |
| Theorem 5, one order realizing all shifts with at most two flips | Written proof at n ≥ 11. The new quantifier allows every subset of short orbits to be omitted. The order can depend on that subset. Small cases include every deletion pattern, with both an integer check in Python and kernel-reduced Lean witnesses. The length-five obstruction concerns simultaneous shifts. |
| Theorem on two flips with full-orbit deletions, Section 9 | Written, reviewed internally. The explicit inequalities and two-surviving-neighbours requirement are essential. For large odd n any fixed fraction below 1/4 of φ(n) is permitted. No equal-parity deletion requirement occurs here. |
| Optimal change bound, Section 9 | One-bit cyclic tours must alternate parity. This necessity is formalized as BandFault.parityNecessary. Combining it with Theorems 1, 2 and 5 and the deletion extension gives the stated optimum. In the asymptotic balanced case sufficiency still relies on Vine. |

## Adversarial checks

* The two directed blocks use opposite choices of incoming and outgoing ports. Keeping one common symmetric restriction could reverse a marked path. All port orbits are full. Splitting the directed blocks is essential.
* Lifting visits a single representative of each orbit, then returns to a rotation of the starting representative. Developing all rotations as a tour on raw words requires full periods. That development does not apply when short vertices remain.
* The random-walk estimates use the bipartite average of two consecutive powers. The hazard calculation separates the first 119 steps from the subsequent uniform bound. The proof of the potential uses the shortest suffix with 120 moves and handles all earlier holds by contraction.
* The entropy argument now expands the matrix into a fractional circulation on the original vertices. Its rank-crossing masses obey the same recurrence as a tour. This eliminates the need to transfer a joint distribution with exact marginals. Expansion is injective on oriented cycles, and forgetting orientation loses at most a factor two.
* In Section 9 two distinct directions have central intervals at distance at least six under all translations. Interior orbits in other families are therefore at distance at least four. The middle-rank detours stay within three flips of their centre. After the middle graph is connected, outer words descend inward. A separate extra vertex deletion is counted before applying the square theorem.
* Two alignments to the last vertex of an inserted path are allowed directly in the cube. They need not have identical intermediate witnesses. The Fourier product uses doubling on the units at odd n and applies also to characters with nontrivial kernel. The two sufficient inequalities are alternatives.

## External theorem

[Article introduction at the checked source revision](https://github.com/emmavine/asymptotic-combinatorics/blob/3720ce01fa3c4f05bae8031b412fae48ecdb5735/arc-marginals/article/source/sections/01-introduction.tex) and [formal interface](https://github.com/emmavine/asymptotic-combinatorics/blob/3720ce01fa3c4f05bae8031b412fae48ecdb5735/arc-marginals/lean/Audit/Equivalence.lean) were inspected. Fingerprints are in logs/sources.txt. The direct Zenodo endpoint returned HTTP 403 in this pass. The external proof and later toolchain were not independently replayed. The hypothesis comparison is as follows.

| Condition | Specialization |
|---|---|
| H1 | Doubly stochastic, no diagonal, at most 2ⁿ indices. |
| H2 | Two classes, equal after balanced deletion and contraction of paths with even edge counts. |
| H3 | Second singular gap at least 1/(8(n⁶+1)), eventually at least n⁻⁷. |
| H4 | Positive entries at least 1/(2n²), eventually at least n⁻³. |
| H5 | At most n^C rows and columns lift to at most 2n^(C+1) words. The norm bound 8√(log₂(2n^(C+1))/n) is eventually at most n^(−1/4) for each fixed C. |

The paper uses fixed a=1/4, B=7 and D=3 with a cutoff function depending on C alone. No numerical test is used to infer how large n must be.

## Reproducibility

The main 109-module component shares 102 identical source modules and their fresh build products with the path article. The remaining seven modules were built here, including the new parity argument, and the main component was replayed over Std. The earlier small-case proofs and diagnostics for the original manuscript are retained under their original filenames. New deletion checks are logged separately as deletions-python.txt and deletions-lean.txt. The check in test_ears.py verifies the four labelled orbits, separation, offset choices and selected omission sets at every odd n from 27 through 151. It does not prove the general detour or Fourier arguments. The original test_paths.py is a numerical diagnostic only.

All reviews in this package are AI-assisted internal reviews. A human expert should check the asymptotic proof, the external theorem and the general two-flip deletion argument before a submission. The companion papers' exact claims do not depend on these remaining checks.
