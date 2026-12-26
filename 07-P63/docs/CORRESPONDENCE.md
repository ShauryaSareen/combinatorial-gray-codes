# Formal-to-manuscript correspondence

## 1. Revised manuscript (paper/)
Manuscript: paper/balanced-star-transpositions.tex. Namespace `P63` unless noted. All names checked with `#check` or `#print axioms` in the audited build, except where the file is named.

| Manuscript | Lean | Difference |
|---|---|---|
| Star graph, balanced | `Original.StarStep`, `CyclicListing`, `EquallyOften`; internally `Star.Edge`, `IsBalanced`; `Original.answer_iff` links them | none |
| Theorem 1, iff n != 4 | `classification`, `answer` | none |
| n(n-2)! per color | `exactFrequency`, `answerExact` | none |
| Theorem 1, symmetry, n >= 5 | `symmetricExistence`, `symmetricAnswer` | none |
| Lemma 2, plain laceability | `layer_laceability`; stronger: `supportedLaceability`, `frozen_laceability` | Lean lists certificates for all 12 odd ends instead of using three classes |
| Theorem 3 | `prescribedSymmetry_six` (n >= 6, with balance); `prescribedSymmetry`, `invariantBalanced`, `prescribedAnswer` (n >= 7) | the plain-bijection form is for n >= 7 |
| Section 2, orbits, representatives | `Q.rep_cover`, `Q.rep_unique`, `Q.orbit_normal`, `Q.gz_inj` | none |
| Section 2, edges and rotation | `Q.step_edge`, `Q.edge_step` | none |
| Section 2, lifting | `Q.lift_unit`, `Q.quotientLift` | none |
| Section 3, starting index | `D.exists_x` | none |
| Section 3, splitting | `Frame.skel` (namespace `Frame`) | none |
| Section 3, blocks and cycle | `Frame.assemble`, `D.quotient_cycle` | Lean cuts S into blocks of six, the last takes the rest |
| Section 4, sufficiency | `D.sufficiency` (n >= 7), `D.sufficiency_six` (n >= 6) | none |
| Section 4, necessity | `Q.necessity`, `Q.necessity_general` (n >= 4) | none |
| Theorem 1 at n = 6 | `Small.six` | Lean uses the certificate of Remark 4, the text uses Section 3 |
| n = 3, 4, 5 | `Small.three`, `Small.no_four`, `Small.five` | n = 4: the text counts all 36 cycles, Lean searches with budget 8 per color |
| Not in the manuscript | `Polygon.table`, `Voltage.joined`, `Star.starLift` | from the replaced construction; not used by the final theorems |

## 2. Claims of the original manuscript (Round08-Star.pdf) and files
Lean names are in namespace `P63`, except `Star`, `Lace`, `Polygon`, `Four` and `Frame`, which are top-level namespaces. "File" is the module in `lean/`.

| Manuscript | Lean | File |
|---|---|---|
| Vertices, star edges, colors | `Star.Board`, `Star.Edge`, `edge_iff`, `Edge.unique` | Star, Interface, Group |
| Same, for bijections `Fin n → Fin n` | `Original.StarStep`, `Original.step_iff` | Original |
| Simple Hamilton cycle with closure | `IsHamCycle`; `Original.CyclicListing` | Interface, Original |
| Length n!; frequency n(n-2)! | `IsHamCycle.length_eq`, `exactFrequency` | Count |
| Signs; every star step is odd | `parity_mul`, `Adj.parity`, `sign_iff` | Parity |
| **Theorem 1, classification** | `classification`, `answer`, `answerExact` | Final |
| **Theorem 1, symmetry of order n-1** | `symmetricExistence`, `symmetricAnswer` | Final |
| Lemma 2, table for r = 4 | `Polygon.table`; `certs_good`, `classify` | Polygon, LaceFour |
| Lemma 2, induction (leaf, bridges, distribution, odd edges, capacity) | `region_layer`, `bridge`, `layers`, `cap`, `pairs_append`, `Laced.join`, `Lace.lemma2` | LaceDefs, LaceBase, Lace |
| **Lemma 2 in full** | `supportedLaceability` | BoardLace |
| Section 2: f has order m, acts freely, keeps parity | `Q.twist_order`, `Q.twist_free`, `parity_twist` | Lift63, Parity |
| Section 2: representatives, complete and unique | `Q.rep_cover`, `Q.rep_unique` | Quotient63 |
| Section 2: additional vertices are the g-orbits | `Q.orbit_normal`, `Q.gz_inj`, `Q.gz_free` | Quotient63Final, Quotient63 |
| Section 2: exact adjacency and change of rotation | `Q.step_edge`, `Q.edge_step` | Quotient63 |
| Section 2: number of quotient vertices n!/m | `Q.quotient_count` | Quotient63Final |
| Section 2: the lift | `Q.voltLift`, `Q.lift_unit`, `Q.quotientLift` | Voltage63, Final63 |
| New construction: splitting the Hamilton cycle of X | `Frame.skel` | Skeleton |
| New construction: layers, x, w, z | `D.dB`, `D.g_first`, `D.g_second`, `D.exists_x` | Direct |
| New construction: tails, inner blocks, layer insertion, assembly | `Frame.tail`, `Frame.inner`, `Frame.absorb`, `Frame.assemble` | Frame |
| New construction: one quotient cycle with total rotation +1 | `D.quotient_cycle` | Cycle |
| **Theorem 3, sufficiency** | `D.sufficiency`, `D.sufficiency_six` (from n = 6) | Direct5 |
| Theorem 3, any two fixed letters | `sufficiency_of_fixed` | Relabel |
| Theorem 3, no reflections; exact order of the rotation | `Q.edge_shift`, `Q.shift_order`, `Q.induced_rotation` | Necessity63, Quotient63Final |
| **Theorem 3, necessity and balance** | `Q.necessity` | Quotient63Final |
| **Theorem 3, both directions** | `prescribedSymmetry`, `invariantBalanced`, `prescribedAnswer` | Final |
| **Theorem 3 from n = 6** (revised manuscript) | `prescribedSymmetry_six` | Final |
| Theorem 3 on ordinary permutations from n = 6 | `Original.prescribedAnswerSix` | SixOriginal |
| Section 5: n = 3 | `Small.three` | Certified |
| Section 5: n = 4, completeness of the search, free start | `Four.allStarts`, `Small.go_complete`, `Small.no_four` | Root, NoFour |
| Section 5: n = 5, 6 certificates on the graph | `Small.valid_sound`, `Small.certified`, `Small.five`, `Small.six` | Walks, Certified |

### Differences between the texts
- The request states Theorem 3 for n ≥ 7. The revised manuscript and `prescribedSymmetry_six` cover n ≥ 6; `prescribedAnswer`, on plain bijections, is for n ≥ 7.
- For n = 6 the printed certificate advances the leaves by three places per block. Lean records the square of that symmetry, which advances them by one and generates the same group of order five.
- Lean's n = 4 result covers cycles of any length bound, any start and any coloring, and first proves that the length is 24.
- The old Sections 3 and 4 have no formal counterpart; see OBLIGATIONS.md.
