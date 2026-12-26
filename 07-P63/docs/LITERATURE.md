# Literature and priority audit for P63 (25 Dec 2026)

**Finding: I found no earlier solution of Q8 / P63.** This is the result of a bounded search, not a proof of priority.

## The question, checked in the sources
- Gregor, Merino, Mütze, *The Hamilton compression of highly symmetric graphs*, arXiv:2205.08126, Q8 (journal: Annals of Combinatorics 28(2), 379-437, doi:10.1007/s00026-023-00674-y). Q8 asks for a balanced Gray code for permutations by star transpositions. It proposes the leaf rotation and a path meeting every orbit once, reports n = 6 by computer, expects all even n >= 6, and notes parity problems for odd n.
- Mütze, *Combinatorial Gray codes, an updated survey*, arXiv:2202.01280 (copy created 31 July 2024), P63: "can all n! permutations be listed by star transpositions, using each of the n - 1 star transpositions equally often?" No solution for n = 4; one known for n = 6.

## What is prior work and what appears new
| Item | Status |
|---|---|
| Rotation, orbit path and its translation; n = 6; failure at n = 4 | Prior (Q8, P63) |
| Hamilton cycles for every transposition tree | Prior: Kompel'makher and Liskovets 1975, Slater 1978 |
| Hamilton laceability for every transposition tree, n >= 4 | Prior: Tchuente 1982 (as reported in Mütze's survey). Star graphs also Hsieh, Chen, Ho 1997/2000 |
| Balanced cycle for every n >= 5, odd n included | No earlier source found |
| Classification of relabelings compatible with the one-step rotation | No earlier source found |
| Laceability with prescribed disjoint alternating hexagons and octagons | No earlier source found; not needed by the final proof |

## Closest items, with the reason each does not settle P63
| Item | How far read | Why it is different |
|---|---|---|
| A. Elboim, *Star Transposition Gray Codes for Multiset Permutations with Uniform Frequency*, Zenodo 10.5281/zenodo.24417542, 21 Nov 2026 | Record in full, text searched | "Uniform frequency" is the number of copies of each symbol. Equal use of the transpositions is not claimed. The title could be misread, so expect the question |
| J.-H. Chang, *Analysis of the Minimum and Maximum Numbers of Edges per Each Dimension...*, J. KIIT 14(6), 2016, 10.14801/jkiit.2016.14.6.111 | Abstract only | Bounds for the edges of one color in a Hamilton cycle of the star graph: at most 5n!/12, and n edges can suffice. The abstract does not mention equal use. **The full text should be read before a novelty claim** |
| R. Lauff, L. Tiemens, arXiv:2507.19293, 2025 | Text searched | Balanced for all transpositions and cyclically adjacent ones; no star transpositions |
| S. Sareen, *Balanced Hamilton cycles in the permutahedron*, Zenodo 10.5281/zenodo.25618399, 25 Dec 2026 | Record only | The author's own P62 preprint: adjacent transpositions |
| Gregor, Merino, Mütze, arXiv:2108.07465 | Known content, not re-read | Existence for multisets, no balance |
| Xue, Deng, Li, Chen, DAM 334 (2023) 68-80 | Record only | Prescribed linear forests, no color counts |
| Araki, Networks 48(3) (2006) 121-124 | Record only | Laceability |

## Where I searched
Web search in English and Korean; arXiv listings, newest first, for "star transposition(s)", balanced Gray codes of permutations, Hamilton compression, transposition graphs and rainbow cycles; Zenodo by phrase, newest first; OpenAlex from January 2025 (six queries, up to December 2026); Crossref for the references. Queries used public terms only.

## Limits
- GitHub's own search was not available here (no linked account). GitHub was covered only through web search.
- The arXiv query combining star graph, Hamilton and permutations returned no entries.
- I did not read the Ars Combinatoria papers (Slater, Tchuente); they are cited as the survey reports them.
- Indexes lag, so work from the last weeks may be missing. Repeat the search on the day of release.

## Recommended wording
"This answers Question (Q8) of Gregor, Merino and Mütze" is supported by the theorem. Avoid "first" or "the first solution". Credit the rotation idea to Q8, as the manuscript does.

## Follow-up search, 26 December 2026

The review rechecked [Q8](https://arxiv.org/pdf/2205.08126#page=34) and [P63](https://arxiv.org/pdf/2202.01280#page=37). Web and repository searches used combinations of “star transpositions”, “balanced”, “Gray codes”, “Hamiltonian”, “P63”, “uniform frequency”, and English and Korean title terms for Chang. GitHub repository searches for three combinations returned no matches. Repository metadata searches miss results that occur only in source files. Dates in the returned web results were unreliable even with date filters. No competing general solution surfaced. The [KCI record](https://www.kci.go.kr/kciportal/ci/sereArticleSearch/ciSereArtiView.kci?sereArticleSearchBean.artiId=ART002117258) gives pages 111–125. Full text of Chang was not available in the reviewed results. The Elboim record reported in the earlier search could not be independently retrieved. No priority claim follows from this search.
