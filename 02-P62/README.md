# Balanced Hamilton cycles in the permutahedron

**Shaurya Sareen**  
Independent Researcher, New Delhi, India  
[ORCID 0009-0007-6564-8050](https://orcid.org/0009-0007-6564-8050)

Preprint 0.1.0 · 25 December 2026 · Unrefereed

A cyclic listing of all permutations uses each of the n−1 adjacent position swaps exactly n(n−2)! times for every n at least five. The proof combines two synchronized walks and an explicit family of insertion paths.

## Contents and reproduction

The build produces main.pdf. Build from the 02-P62 directory with a standard TeX Live installation including Latin Modern, AMS packages, microtype, PGF/TikZ, booktabs, fancyhdr, geometry and hyperref. Bibliography entries are in references.bib.

```sh
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

For the independent numerical checks use Python 3.10 or newer with assertions enabled. No third-party Python dependencies are required. For the formal checks install Lean 4.26.0 with its standard library and use Bash. The replay script builds in an empty temporary directory. Run these commands from the 02-P62 directory.

```sh
python3 verification/check.py > actual.txt
diff -u verification/results.txt actual.txt
bash verification/lean/verify.sh
```

The recorded kernel output is in verification/lean/replay.log. The target declarations use propositional extensionality, classical choice and quotient soundness. A completed run ends with a kernel replay success line. The version of Lean matters. A standard Lean installation supplies Std.

## Proof scope and limitations

The universal theorem uses no external mathematical theorem. Its numerical inputs are the three short digit blocks and all 84 pairs of local switch lists in certificates.tex. The checker reads that file directly, so keep it beside main.tex. It builds an undirected graph in every tested fibre and recovers labels by comparing the actual permutations. It also compares enumeration of Hamilton cycles at order four with enumeration of complements of perfect matchings.

The earlier Stage-8-Proofs archive supplied the P62 Lean files, kernel script and finite witnesses. The manuscript has been reworked from the construction, including a separate argument for the known order-four exception. Theorem P62.balanced_permutations in Ordinary.lean asserts exactly one departure for each permutation, closed linear swaps and equality of label counts for all n≥5. Counting yields the numerical formula. The order-four argument is outside that theorem.

A fresh replay passed for 794 declarations above Std, including 608 theorem declarations counting auxiliaries. The Python checker separately passed all 84 table identities, all 609 paired choices of size and deficit from 8 through 36, complete cycles of orders 5 through 9, and both order-four enumerations. These tests check the printed data separately from Lean's internal representation. They neither replace the general proof nor verify automatic equivalence of the two source encodings.

## Provenance and release status

Generative AI systems contributed substantially to mathematical development, formalization, code, adversarial checks, literature searches and drafting. The formal sources were inherited and rebuilt. Numerical checks were written separately for this preprint. Neither the AI review nor a kernel replay constitutes peer review.

Preprint DOI https://doi.org/10.5281/zenodo.25618399

## Licensing

The manuscript, LaTeX sources and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The Lean and Python code and shell scripts are licensed under the MIT License (see LICENSE-MIT.txt).
