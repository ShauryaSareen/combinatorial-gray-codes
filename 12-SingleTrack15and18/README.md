# Optimal binary single-track Gray codes at lengths 15 and 18

Shaurya Sareen · 30 December 2026 · Unrefereed preprint · Version 1.0.0

[Read the preprint](main.pdf)

We determine the maximum periods of binary single-track Gray codes with arbitrary offsets at lengths 15 and 18. They are 32,760 and 262,080. A projection retaining the labels of transition times rules out period 262,116 at length 18. We give five explicit tracks, distinguish reduced coset layouts, and derive further upper bounds at lengths 54 and 162.

## Reproduction

From this folder use Bash, Python 3.10 or later with assertions enabled, Lean 4.26.0 and Tectonic 0.17.0. Tectonic may download its TeX bundle on first use. Verify checksums before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh > local.log
diff -u replay.log local.log
bash lean/build.sh
tectonic main.tex
~~~

The five tracks witness the lower bounds. The programs verify row distinctness, wraparound, change masks, compact schedules and selected arithmetic exclusions. The final check compares the four optimal witnesses with the Lean certificate inputs. Rejections in the log are deliberate negative controls.

## Formal verification

The Lean model proves the four exact maxima of Theorem 1 in Regular.table. Circular.upperBounds proves both bounds in Theorem 4. At length 54 this edition proves a loss of at least 1,108, and at 162 a loss of at least 268,435,540. Circular.lastCase treats the remaining equivalence at 54. Some intermediate arguments differ from those in the text. The upper bounds at 54 and 162 make no claim of attainment.

The reduced witnesses use evenly spaced heads after reordering, allowing half-period shifts at 18. To regenerate their sources in a scratch copy, change to lean/ and run python3 makereg.py 15 18 with NumPy installed. The build uses the supplied certificates and requires no generator.

The Lean script compiles in a temporary directory. See lean/build.log for the recorded replay and the list of checked declarations or axiom reports. Counts include generated helpers. The computational output is in replay.log.

## Status

AI systems contributed substantially to mathematical development, computation, checking and writing. These are internal checks. The manuscript has not undergone independent peer review. The file metadata.json provides descriptive fields for cataloguing.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX source, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean, Python, C++ and shell code are distributed under the [MIT License](LICENSE-MIT.txt).
