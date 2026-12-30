# Hamiltonian assembly under two simultaneous circuit constraints

Shaurya Sareen · 30 December 2026 · Unrefereed preprint · Version 1.0.0

[Read the preprint](main.pdf)

For two fixed return permutations at transposition distance d, we join any two simultaneous single-circuit settings by changing at most 2d+2 disjoint switches per step. Each switch changes at most once. A common bipartition of the crossing graphs improves the bound to d+2, sharp for all even d. The proof derives a rank inequality for minimal pairs of binary alternating matrices.

## Reproduction

From this folder use Bash, Python 3.10 or later with assertions enabled, Lean 4.26.0 and Tectonic 0.17.0. A C++17 compiler available as g++ is required. Tectonic may download its TeX bundle on first use. Verify checksums before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh > local.log
diff -u replay.log local.log
bash lean/build.sh
tectonic main.tex
~~~

The Python and C++ programs check local relations, example settings, extremal constructions and the rank inequalities through order eight. The order-eight checker weights by the orbit size of the first matrix. It finds 74,506,320 labelled ordered minimal pairs. The return tests cover 87,380 settings.

## Formal verification

TwoTours.simultaneous verifies the two constant successful settings for the cyclic family. TwoTours.distanceData identifies the opposite shifts. SixSwitch.onlyTwo verifies the six-switch example. Switches.connect and Switches.gap assume the minimal-pair bound. The general rank inequality, matrix-to-circuit correspondence and stronger bipartite result rely on the manuscript. Finite checks do not prove the general inequality.

The Lean script compiles in a temporary directory. See lean/build.log for the recorded replay and the list of checked declarations or axiom reports. Counts include generated helpers. The computational output is in replay.log.

## Status

AI systems contributed substantially to mathematical development, computation, checking and writing. These are internal checks. The manuscript has not undergone independent peer review. The file metadata.json provides descriptive fields for cataloguing.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX source, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean, Python, C++ and shell code are distributed under the [MIT License](LICENSE-MIT.txt).
