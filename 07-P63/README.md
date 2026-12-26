# Balanced star transposition Gray codes: a complete Lean proof of P63

26 December 2026 · Shaurya Sareen · [Preprint DOI](https://doi.org/10.5281/zenodo.25647359) · [PDF](paper/balanced-star-transpositions.pdf) · [Licenses](LICENSE.md) · [AI disclosure](docs/AI-DISCLOSURE.md)

For every n ≥ 3 there is a cyclic listing of all permutations of n letters, by exchanges of the first entry with another one, in which every exchange is used equally often, **if and only if n ≠ 4**. Each of the n−1 star transpositions is then used exactly n(n−2)! times, closing step included. This answers Q8 of Gregor, Merino and Mütze, listed as P63 in Mütze's survey of combinatorial Gray codes.

The repository contains a proof in Lean 4.26.0 (Std only, no Mathlib) of this classification and of two stronger statements:
- for every n ≥ 5 there is a solution with a symmetry of order n−1 that is transitive on the colors;
- for n ≥ 6 and a letter permutation t with two fixed letters and t^(n−1) = 1, a Hamilton cycle invariant under the one-step leaf rotation combined with t exists exactly when sign(t) = (−1)^(n−2), and every such cycle is balanced.

## Check it
With Lean 4.26.0 and Python 3 on the path:

    bash lean/verify.sh

This makes a clean build of 49 modules, scans for forbidden words, inspects the axioms and sends every declaration through the Lean kernel again, module by module. Replay runs sequentially to limit peak memory. `cd lean && lake build` also works, without the replay. `bash checks/run.sh` runs the supplementary Python checks.

## Where to look
| Path | Content |
|---|---|
| `lean/Final.lean`, `lean/SixOriginal.lean` | the final theorems |
| `lean/Original.lean`, `lean/OriginalSymmetry.lean` | the statements in the terms of the original question |
| `paper/` | manuscript, LaTeX and PDF |
| `docs/THEOREMS.md` | exact statements |
| `docs/CORRESPONDENCE.md` | manuscript claims against Lean names |
| `docs/OBLIGATIONS.md` | status and what remains |
| `docs/DECLARATION-AUDIT.md`, `docs/ADVERSARIAL-AUDIT.md` | audits |
| `docs/LITERATURE.md` | literature and priority |
| `docs/AI-DISCLOSURE.md` | contribution of AI systems |
| `audit/` | programs and logs of the independent audit |
| `logs/` | build, axiom, replay and check logs |

The proof has not had external peer review.
