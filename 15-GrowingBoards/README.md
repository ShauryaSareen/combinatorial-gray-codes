# Covering words by single-site edits on growing boards over finite alphabets

Shaurya Sareen · 30 December 2026 · Unrefereed preprint · Version 1.0.0

[Read the preprint](main.pdf)

Starting with a blank board of k+s cells, we display all length-k words over a fixed alphabet of size a by editing one cell at a time. For s tending to infinity and a nonzero-cell cap B at least k, the minimum cost is asymptotic to a^k divided by the minimum of s+1, k and B/(1−1/a)−k. A reversible register and Gray traversals of subcubes give the upper bound.

## Reproduction

From this folder use Bash, Python 3.10 or later with assertions enabled, Lean 4.26.0 and Tectonic 0.17.0. Tectonic may download its TeX bundle on first use. Verify checksums before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh > local.log
diff -u replay.log local.log
bash lean/build.sh
tectonic main.tex
~~~

The tests cover 216 binary selection cases, lag ranks through length 1024, alphabets of sizes two through ten, support spans and 78 register lag counts.

## Formal verification

Coverage.everyTarget handles every valid target of length at least two before omissions for the cap. Subcube.gray gives the tour under the hypothesis that the subcube is legal. Lag.count bounds the number of colliding words under the stated lag hypotheses. The construction of free coordinates, probability estimates, repairs and asymptotic error bounds are outside this formal proof.

The Lean script compiles in a temporary directory. See lean/build.log for the recorded replay and the list of checked declarations or axiom reports. Counts include generated helpers. The computational output is in replay.log.

## Status

AI systems contributed substantially to mathematical development, computation, checking and writing. These are internal checks. The manuscript has not undergone independent peer review. The file metadata.json provides descriptive fields for cataloguing.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX source, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean, Python, C++ and shell code are distributed under the [MIT License](LICENSE-MIT.txt).
