# Hamilton cycles with prescribed rotations in symmetric bands of binary necklaces

Shaurya Sareen · 30 December 2026 · Unrefereed preprint v1.0.0

The first three theorems concern sufficiently large odd lengths. The two-change result applies to every odd length at least five. The companion preprints on [cutoffs 1–3](https://doi.org/10.5281/zenodo.25633739) and [cutoffs 4–6](https://doi.org/10.5281/zenodo.25705558) give exact one-bit existence without requiring all closing rotations.

## Read and check

Read [paper/main.pdf](paper/main.pdf) and [the proof notes](REVIEW.md). The first three theorems are asymptotic. The small-case tests do not locate an effective threshold.

Run the following commands in sequence from this directory with a pinned Lean 4.26.0 and standard library, Bash, Python 3.10 or newer, and pdfLaTeX with BibTeX and Latin Modern. No mathlib download is needed. The numerical experiment in test_paths.py additionally uses NumPy and SciPy. The archived package versions are in verification/requirements.txt.

~~~bash
sha256sum -c SHA256SUMS
bash verification/build.sh
bash verification/small.sh
bash verification/SmallBands/verify.sh
python3 verification/Deletions/gen.py
bash verification/Deletions/verify.sh
python3 verification/check_article.py | diff - logs/article.txt
python3 verification/test_ears.py
python3 verification/test_square.py
python3 verification/test_faults.py
OPENBLAS_NUM_THREADS=1 python3 verification/test_paths.py
bash paper/build.sh
~~~

The two directories SmallBands and Deletions define separate modules with the same name. Each verifier uses its own temporary directory. Keep them separate. The main verification script rebuilds the entire formal component in a new directory. The working build recorded here shared byte-identical dependencies with the path article. The compact arithmetic checks for the new length-nine omissions and the main developments have separate replays. Archived supplementary experiments and the original no-deletion small certificates are retained for reproducibility.

The proof depends on prior results as cited in the manuscript. A file fingerprint is not an endorsement by the cited authors. No third-party paper or preprint is bundled.

## Release checks

The pivot, square, path and fault diagnostics reproduced the archived outputs using the package versions in verification/requirements.txt. The ear tests and the nine length-nine deletion cases also reproduced their outputs. Use bash verification/checks.sh for the first four comparisons. Run in a fresh extraction since the Lean build rewrites logs. Check the SHA256SUMS manifest before rebuilding.

Lean logs come from the earlier verification described in REVIEW.md. The external entropy inequality and admissibility conditions were compared with the cited source revision. Its proof was not independently replayed. The general one-bit, counting and two-change arguments require the written proofs. The paper describes AI contributions.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX sources, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is distributed under the [MIT License](LICENSE-MIT.txt).
