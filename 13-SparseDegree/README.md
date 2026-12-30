# Independent-set Gray codes with sparse vertices of high degree

Shaurya Sareen · 30 December 2026 · Unrefereed preprint · Version 1.0.0

[Read the preprint](main.pdf)

We give a pathwise degree condition under which the parity criterion for Gray listings of independent sets holds for sufficiently large bounded-degree graphs. It includes graphs of maximum degree eight whose degree-eight vertices are pairwise at distance at least seven. We also bound the performance of a two-type first moment argument.

## Reproduction

From this folder use Bash, Python 3.10 or later with assertions enabled, Lean 4.26.0 and Tectonic 0.17.0. Tectonic may download its TeX bundle on first use. Verify checksums before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh > local.log
diff -u replay.log local.log
bash lean/build.sh
tectonic main.tex
~~~

Two programs check rational bounds for the contraction and the 433 feasible profiles. The minimum of the tested maximum occurs at (6, 6, 3). The second program also checks cycle conditioning through eight groups.

## Formal verification

SparseGraph.largePart verifies the weighted partition, domination and size estimate. Profile.productBound and Profile.allBudgets handle the product and rational tests, including nonmaximal degree budgets. The influence recursion, analytic bounds, variance transfer, application of Vine’s theorems and first-moment interpretation are outside this formal proof. The result for maximum degree eight requires the stated sparsity condition.

The Lean script compiles in a temporary directory. See lean/build.log for the recorded replay and the list of checked declarations or axiom reports. Counts include generated helpers. The computational output is in replay.log.

## Status

AI systems contributed substantially to mathematical development, computation, checking and writing. These are internal checks. The manuscript has not undergone independent peer review. The file metadata.json provides descriptive fields for cataloguing.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX source, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean, Python, C++ and shell code are distributed under the [MIT License](LICENSE-MIT.txt).
