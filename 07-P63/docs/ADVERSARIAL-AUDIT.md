# Independent adversarial audit of the P63 proof (worker 6, 25 Dec 2026)

**Verdict: no mathematical defect found. The main theorem and the prescribed-symmetry theorem are proved in Lean 4.26.0 without hypotheses, and the exported statements say what Q8 and P63 ask.** This supports classification A for the Lean sources listed in audit/independent-rebuild.log.

This audit was done by Claude, the same AI system that produced the new construction and the Lean proofs, in a separate session. It is not external peer review.

## 1. What I ran myself
| Check | Result | Evidence |
|---|---|---|
| Fresh official Lean 4.26.0, all sources copied to an empty folder, clean build | 48 modules, no error | audit/independent-rebuild.log |
| Forbidden words (sorry, admit, native_decide, axiom, unsafe, implemented_by, extern) | none in code | same (build.py scan) |
| Axioms of every exported theorem | propext, Classical.choice, Quot.sound only | same |
| Module-by-module kernel replay, all theorems | 48 modules pass | same |
| Theorem 1 restated with every project definition written out | follows from `P63.answer` | audit/AuditStatements.lean, .log |
| Own program for the new construction: orbits computed from f on real permutations, random choices of x, Hamilton cycle, split and layer paths | 245 of 245 lifted cycles spanning, simple, closed, balanced, invariant; shift always 1 | audit/audit_direct.py, .log |
| Every finite claim printed in the manuscript | pass | audit/manuscript_checks.py, .log |

Coverage of audit_direct.py: n = 6 (the only admissible twist, 60 runs), n = 7 (all 30 twists, 6 runs each, both cases of the split), n = 8 (the only twist, 3 runs), n = 9 (2 of 336 twists). It shares no code with direct.py or star.py.
The rebuild uses the same kernel and the project's own replay script (which I read), so it is not a check by a second proof checker.

## 2. The final statements
Read before the authors' own reviews. `Original.lean` and `OriginalSymmetry.lean` state the results for bijections `Fin n -> Fin n`.
- `answer`: a listing has length >= 3, contains every bijection exactly once, every step exchanges position 0 with a position i != 0, the closing step included, and all n-1 positions are used equally often. Exists iff n != 4, for n >= 3. This is Q8 and P63.
- `answerExact`, `exactFrequency`: each position is used n (n-2)! times, in every balanced cycle.
- `symmetricAnswer`: a leaf permutation, transitive on the leaves and fixing the center, with a letter permutation, shifts the listing by s places, and the shift has order exactly n-1. For n >= 5.
- `prescribedAnswer`: any letter permutation t with two fixed letters and t^(n-1) = 1, no restriction to involutions; invariance of the edge set, so reflections are allowed; existence iff sgn t = (-1)^(n-2); and every invariant cycle is balanced. For n >= 7.
- No definition contains the conclusion, the quotient, or a hypothesis taken from the construction. The sign is defined by inversions; I evaluated it on an even and an odd example.
- `prescribedSymmetry_six` (added to Final.lean after the first pass): Theorem 3 with balance for every n >= 6, in the board model. Read, compiled and replayed; I had also derived the existence half on my own (`auditSymmetry_six`).
- What the final proofs use (audit/Uses.log): `quotient_cycle`, `layer_laceability`, `quotientLift` and the n = 4 search. They do not use `starLift`, `Polygon.table`, `Voltage.joined` or `supportedLaceability`.

## 3. The construction that is actually proved
Sections 3 and 4 of Round08-Star.pdf (two cycles, supported polygons, rerouting, join, letter 3) were **replaced** by one directly written cycle in the quotient. I rebuilt each step by hand for all k = n-2 >= 4 and all admissible t:
| Attack | Finding |
|---|---|
| Is w well defined, of the other parity, and never adjacent to x? | Yes. B_x = D_{1,w}; g preserves parity; x is chosen so that w and x differ at indices 2, 3, 4. Such x exists for every t (finite check, `exists_x`) |
| Degenerate split (short arc of length 2) | Separate case, correct; sampled in the runs |
| Is S long enough for k-3 blocks, also at k = 4? | Yes, k! >= 12k - 24, with equality at k = 4 |
| Repeated or missing vertices | C_f is used just before T(F), which omits exactly C_f. The blocks I(G) use all four vertices of each index. H_x is entered from g^2 A_x and left to A_x |
| Parity of every pair of layer ends | Each block ends at the parity of x, and the next entry has the other parity |
| L_2 to L_{k-1} each used once, L_1 and L_k by the B and C vertices | Yes, also at k = 4 |
| Total rotation | -1 + 1 + 0 + 2 - 1 = +1, from the walk itself, not from an abstract sum |
| Special letters, inverse relabeling, w_2 = t(3) | No longer occur |
The original Sections 3 and 4 were neither formalised nor re-audited here. No defect in them is claimed. They should not be described as verified.

## 4. Other parts
- **Lemma 2.** `supportedLaceability` matches the old Lemma 2: r = m+1 >= 4, arbitrary ends of opposite parity, at most r!/24 requests of 6 or 8, disjoint simple closed polygons whose alternate edges are odd edges of the path. The final proof needs only the version without polygons.
- **n = 4.** `no_four` covers every length, start and color function. Length 24 is derived, the start is moved to 0123 by a relabeling, balance gives 8 uses per leaf, and `go_complete` shows that a closed walk within budget 8, 8, 8 makes the search return true, whereas it returns false. My separate search finds 36 directed cycles, all with counts 4, 10, 10.
- **n = 5, 6.** `certified` derives distinctness and closure from the checker, and coverage from a separate test over all words with distinct digits.
- **Quotient and lift.** Representatives cover and are unique, steps are exactly the edges, and `lift_unit` handles any invertible total rotation. No external hypothesis remains.
- **Necessity.** Reflections are excluded because the action has order m > 2, and the step is a multiple of the even number n!/m.
- **Circularity.** The import order is linear: definitions, laceability, quotient, construction, final theorems.

## 5. Corrections to the earlier text
1. Plain laceability is due to Tchuente (1982) for all transposition trees. The draft had no reference, and the earlier audit credited Hsieh, Chen and Ho (1997/2000).
2. The scope of Theorem 3 can be n >= 6.
3. The old closing sentence, that the work has not undergone full proof-assistant verification, is outdated.

## 6. What remains
- Replay with an independent checker, and external human review: not done.
- The author must approve the AI-use paragraph in the manuscript; it is a proposal.
- Novelty rests on a bounded search (LITERATURE.md).
