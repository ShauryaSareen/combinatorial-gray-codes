# Covering binary words by single-site edits with one extra cell

Shaurya Sareen · 30 December 2026 · Unrefereed preprint v1.0.0

The manuscript is in paper/main.pdf. The cost of seeing every binary word of length k on k+1 zero-padded cells is 2^k/5 + O(k^4) single-bit changes, even with a cap of k ones. The estimates concern a walk starting from the blank board with a free endpoint.

## Reproduction

Run from this folder in a fresh extraction. Use Bash, GNU coreutils, Python 3.10 or newer with assertions enabled, pdfLaTeX and Lean 4.26.0 with its standard library. No Mathlib dependency is needed. Check the manifest before rebuilding.

    sha256sum -c SHA256SUMS
    python3 checks/window-check.py | diff - checks/window-check.log
    python3 checks/coverage.py | diff - checks/coverage.log
    bash lean/check.sh
    bash paper/build.sh

The first script checks the packing, the overhead sum and the 144 combinations of filler lengths and end states. The second computes all padded windows on selected boards and adds the permitted exceptions, through k=16. Both output comparisons passed during preparation. Neither computes optimal walks by exhaustive search.

## Formal proof guide

Start with Model.lean for the literal padded read and flip rules, then Theorem8.lean for Edits.theorem8 and Edits.limit8. Lower.lean proves the packing estimate. Coverage.lean combines traversal and repairs. Bridge.lean gives Transfer.equivalent for a second line model. The module numbers follow an earlier, wider development. Only the transitive imports for these endpoints and the replay harness are included. The bridge pulls in several general results that the direct binary proof does not require.

The archived full build in checks/archived-lean.log includes additional modules from the wider development. The focused script uses the same modules for the cited statements. The Lean logs record an earlier build and kernel replay, not a new replay of this extraction. The Python checks and internal AI-assisted reviews do not constitute external peer review. See the paper for contribution disclosures.

## Reuse

© 2026 Shaurya Sareen. The manuscript, LaTeX sources, documentation and data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is distributed under the [MIT License](LICENSE-MIT.txt).
