# Frontier Combinatorial Gray Codes

**Shaurya Sareen** · Independent researcher, New Delhi, India · [ORCID](https://orcid.org/0009-0007-6564-8050)

## Preprints

### [Covering binary words by single-site edits with one extra cell](10-WindowCoverage/paper/main.pdf)

30 December 2026 · Version 1.0.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25787829)

A zero-padded board of *k* + 1 writable cells needs $2^k/5 + O(k^4)$ single-bit changes to display every length-*k* binary word. The estimate holds even when at least one cell must remain zero.

[Proof guide and reproducibility](10-WindowCoverage/README.md) · [Lean statements](10-WindowCoverage/lean/Theorem8.lean) · [Coverage checks](10-WindowCoverage/checks/coverage.py)

### [Hamilton cycles with prescribed rotations in symmetric bands of binary necklaces](11-PrescribedRotations/paper/main.pdf)

30 December 2026 · Version 1.0.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25787855)

For all sufficiently large odd lengths, each symmetric band of nonconstant binary necklaces has a single one-bit Hamilton cycle supporting every closing rotation. The proof invokes Vine’s realization theorem. At every odd length from five onwards, two changes suffice independently of that theorem.

[Reproduction instructions](11-PrescribedRotations/README.md) · [Proof dependencies and formal scope](11-PrescribedRotations/REVIEW.md) · [Checks of the printed certificates](11-PrescribedRotations/verification/check_article.py)

### [Balanced Hamilton cycles for transposition trees](08-TranspositionTrees/paper/main.pdf)

28 December 2026 · Version 1.0.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25705536)

For every tree on *n* ≥ 3 positions, a Hamilton cycle using each tree transposition equally often exists exactly when *n* ≠ 4. Each occurs *n*(*n*−2)! times, including closure.

[Computer-assisted proof, reproduction instructions and AI disclosure](08-TranspositionTrees/README.md)

### [Hamilton cycles in symmetric necklace bands at cutoffs four, five and six](09-NecklaceBands/paper/main.pdf)

28 December 2026 · Version 1.0.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25705558)

For cutoffs *r* = 4, 5, 6 and every odd *n* ≥ 2*r* + 1, binary rotation classes of weights *r* through *n* − *r* admit a one-bit Hamilton cycle.

[Computer-assisted proof, reproduction instructions and AI disclosure](09-NecklaceBands/README.md)

### [Balanced star transpositions by a cyclic lift](07-P63/paper/balanced-star-transpositions.pdf)

26 December 2026 · Version 1.0.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25647359)

For *n* ≥ 3, a balanced cyclic listing of all permutations by star transpositions exists exactly when *n* ≠ 4. Each star transposition occurs *n*(*n*−2)! times, including the closing step. The paper also classifies prescribed symmetries with two fixed letters for *n* ≥ 6.

[Reproduction instructions](07-P63/README.md) · [Lean theorems](07-P63/lean/Final.lean) · [Verification review](07-P63/docs/REVIEW.md) · [AI disclosure](07-P63/docs/AI-DISCLOSURE.md)

### [Unit-step Gray paths and cycles for necklaces](01-03-04-Necklaces/paper/main.pdf)

25 December 2026 · Version 1.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25633739)

For words of length *n* on *b* ≥ 2 ordered symbols, a unit-step Gray path through all rotation classes exists exactly when *n* is odd or (*n*, *b*) = (2, 2). The paper also constructs one-bit cycles in the three widest nontrivial symmetric weight bands at admissible odd lengths.

[Reproduction instructions](01-03-04-Necklaces/README.md) · [Lean statements](01-03-04-Necklaces/proof/Exact.lean) · [Proof guide](01-03-04-Necklaces/FORMAL.md) · [Licenses](01-03-04-Necklaces/LICENSE.md)

### [Balanced Hamilton cycles in the permutahedron](02-P62/P62-preprint-v0.1.0.pdf)

25 December 2026 · Version 0.1.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25618399)

For every *n* ≥ 5, the construction visits every permutation exactly once in a cycle. Each of the *n* − 1 adjacent position swaps occurs exactly *n*(*n* − 2)! times, including the closing step.

[Reproduction instructions](02-P62/README.md) · [Lean 4.26.0 proofs](02-P62/verification/lean) · [Numerical checks](02-P62/verification/check.py)

The Lean theorem establishes the cycle and equal swap counts. The explicit count follows by summation. See the paper for the proof and the disclosure of substantial generative AI assistance in research, formalization, testing and writing.

### [Optimal binary single-track Gray codes at odd prime powers](05-SingleTrack/05-SingleTrack-v0.3.0.pdf)

25 December 2026 · Version 0.3.0 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25632578)

For odd prime powers *n* = *p*^*k* with *k* ≥ 2, the maximum period is $2^n - 2^{n/p}$ for arbitrary head positions. The construction gives a tour of full-period binary necklaces for every closing rotation.

[Proof guide and disclosure](05-SingleTrack/README.md) · [Lean statements](05-SingleTrack/lean/Main.lean) · [Kernel replay](05-SingleTrack/verification.log)

### [One-bit Gray codes for unlabeled neckties](06-Neckties/main.pdf)

25 December 2026 · Version 0.2.1 · Unrefereed preprint · [Zenodo DOI](https://doi.org/10.5281/zenodo.25620361)

Under reversal and complementation, one-bit paths exist exactly when the positive length is not divisible by four. Cycles additionally require length at least five. The paper extends the classification to arbitrary coordinate involutions.

[Reproduction instructions and AI disclosure](06-Neckties/README.md) · [Lean proofs](06-Neckties/verification/lean) · [Verification report](06-Neckties/verification/REPORT.md)

## Reuse

The manuscript, LaTeX sources and documentation are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean, C++, Python and shell code uses the [MIT License](02-P62/LICENSE-MIT.txt).
