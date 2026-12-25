# One-bit Gray codes for unlabeled neckties

Shaurya Sareen · Independent Researcher, New Delhi, India · [ORCID](https://orcid.org/0009-0007-6564-8050)

Unrefereed preprint 0.2.1 · 25 December 2026

[Manuscript](main.pdf) · [Verification report](verification/REPORT.md) · [Priority review](PRIORITY.md) · [Full build and replay](logs/clean.log)

For binary words under reversal and complementation, one-bit paths exist exactly when 4 does not divide the positive length. A cycle of at least three words exists exactly when the path condition holds and the length is at least five. Every length from three on admits a cyclic listing changing one or two bits.

For an arbitrary coordinate involution R on n positive coordinates a path exists exactly when R has a fixed point or n is 2 modulo 4. Cycles require the same condition and n at least three, with R the identity at n = 3. Every move is between actual representatives. Rotations are excluded from the action.

## Reproduction

Install Lean 4.26.0, Bash, GNU coreutils, diff and Python 3.10 or later. Run from this directory. The toolchain is pinned in verification/lean. Use the release binary on PATH or install the named version in elan. No external Lean or Python packages are required.

```sh
sha256sum -c SHA256SUMS
bash verify.sh
```

The wrapper verifies both Python transcripts, builds in a new directory with warnings as errors, prints the formal definitions and axiom sets, replays the safe project declarations in a fresh environment and compares the transcript with the recorded one. From verification/lean you may run bash verify.sh alone or use lake build to build the proof library. The latter omits the review utilities. The log in logs/lake.log records the separate Lake build. All theorem dependencies are present.

With pdfLaTeX, BibTeX, Latin Modern, AMS, microtype, booktabs, fancyhdr, geometry, TikZ and hyperref, run bash build.sh to regenerate main.pdf. A different TeX installation can change the output bytes.

## Release record

The proof and computations have not undergone peer review. Shaurya Sareen selected the questions and directed the project. ChatGPT and Claude contributed substantial mathematical work, formalization, criticism, computation and drafting. This revision includes new AI-developed endpoint constructions and coordinate proofs. No claim of priority is made.

## Reuse

The manuscript, LaTeX sources and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean, Python and shell code are available under the [MIT License](LICENSE-MIT.txt).
