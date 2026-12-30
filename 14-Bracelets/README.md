# Two-change Gray codes for binary bracelets and regular group actions

Shaurya Sareen · 30 December 2026 · Unrefereed preprint · Version 1.0.0

[Read the preprint](main.pdf)

We give cyclic two-change listings of actual representatives for binary bracelets, folded bracelets and binary words under regular translations and complementation. Path endpoints can be prescribed as distinct bracelet classes, with one exception in the ordinary case at length three. The even folded case uses a decomposition by parity of position.

## Reproduction

From this folder use Bash, Python 3.10 or later with assertions enabled, Lean 4.26.0 and Tectonic 0.17.0. Tectonic may download its TeX bundle on first use. Verify checksums before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh > local.log
diff -u replay.log local.log
bash lean/build.sh
tectonic main.tex
~~~

The endpoint checkers assert the exact lists of exceptions. Further tests cover the even folded decomposition through length 20, small regular actions, 1,305 subsets for deletion rigidity and the eleven insertion rows.

## Formal verification

Deletion.classification proves the equivalence between identical deletion orbits and a right coset for sets of at least three points. Fold.evenClosure and Fold.seamCycle handle closure and a transversal construction under explicit hypotheses. The full walk constructions, endpoint splices and regular-action insertions are proved in the manuscript.

The Lean script compiles in a temporary directory. See lean/build.log for the recorded replay and the list of checked declarations or axiom reports. Counts include generated helpers. The computational output is in replay.log.

## Status

AI systems contributed substantially to mathematical development, computation, checking and writing. These are internal checks. The manuscript has not undergone independent peer review. The file metadata.json provides descriptive fields for cataloguing.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX source, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean, Python, C++ and shell code are distributed under the [MIT License](LICENSE-MIT.txt).
