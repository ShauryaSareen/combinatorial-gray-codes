# Hamilton cycles in symmetric necklace bands at cutoffs four, five and six

Shaurya Sareen · [ORCID](https://orcid.org/0009-0007-6564-8050) · 28 December 2026 · 1.0.0 · Unrefereed preprint

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification package](https://doi.org/10.5281/zenodo.25705558)

For each cutoff r in {4, 5, 6} and every odd n ≥ 2r + 1, the paper constructs a Hamilton cycle on binary rotation classes of weights r through n − r. Adjacency means that some representatives differ in one bit. All periods are included. The [earlier preprint](https://doi.org/10.5281/zenodo.25633739) addresses cutoffs 1, 2 and 3. Neither prescribed rotations nor a uniform result for arbitrary cutoffs is claimed here.

## Getting the evidence

Download the complete [Zenodo archive](https://doi.org/10.5281/zenodo.25705558) and extract it, or run the following from this GitHub directory to assemble the same evidence file.

    cat parts/evidence.zip.* > evidence.zip
    echo '04d7e930d6cb3fb9cd559326c6bba654fb84f5f2976388d00db8df21f361a2e3  evidence.zip' | sha256sum -c -

## Reproduction

Build the standalone source in a clean directory by running pdflatex three times on main.tex with a standard TeX Live installation. The finite calculations form part of the proof. For an offline replay on case-sensitive 64-bit Linux use Bash, GNU coreutils, g++ with C++17, Python 3.10 or newer and several GB of RAM. Keep assertions enabled.

    unzip evidence.zip
    cd evidence
    sha256sum -c SHA256SUMS
    bash check.sh
    python3 review/reflected-drop.py | diff - postfreeze.log
    python3 review/bounds.py | diff - bounds.log

All 19 generated logs matched the reference files in the release review. Twenty direct orders cover 25,441,730 visits across instances, including 112 visits to classes of shorter period. Matching checks cover 16,887,830 requests at cutoff five and 101,400,765 at six. The two symbolic frontiers are empty at depth 16. See the supplement for details. The unbounded argument relies on written mathematics. The tests do not establish every geometric step or constitute Lean verification.

## Contributions and licensing

Shaurya Sareen directed the research. The project used Claude and OpenAI tools extensively in proof development, computational checks and writing. See the paper's contributions section and the supplement for details.

© 2026 Shaurya Sareen. Manuscript, documentation and data under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code under the MIT license in the verification package.
