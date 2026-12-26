# Audit of the supplied Lean checkpoint (Workstream 1)

I rebuilt the supplied sources unchanged with Lean 4.26.0 and ran their own replay scripts: every module compiled, and the Replay, ReplayTwists and ReplayFour stages all passed (logs/original-checkpoint.log). The numbers and axiom lists agree with verified.log. **No unsound declaration was found.** What was missing was the link from the certificates and the conditional lift to the graph question. The last column says where that link is now proved.

| Declaration | What it really says | Finding | Link added |
|---|---|---|---|
| `Star.Board` | A bijection slots -> letters, both `Option (Fin m)` | Correct; n = m+1. Slots and letters share a type, which is harmless | `Original.enc`, `dec`: bijections `Fin n -> Fin n` |
| `Star.swap`, `Star.Edge x y i` | y is x with center and leaf i exchanged | Correct; the color is the actual leaf position | `edge_iff`, `Edge.unique`, `Original.step_iff` |
| `Star.rot`, `cancel`, `full` | Addition mod m and its bijectivity | Correct | `rot_eq` |
| `Star.push`, `pull`, `pinj`, `pfull`, `left`, `right`, `commute` | Leaf rotation on slots | Correct | `turn`, `pow_turn_some` |
| `Star.Twist` | Labels `lab j` with a cyclic step law and two fixed letters | Correct, though not obvious: the step law forces `lab 0 = 1` and `lab j = t^j` | `Twist.lab_eq`, `Twist.admissible`, `exists_twist`: same as t^m = 1 with two fixed letters |
| `Star.act`, `evalPush`, `auto`, `free`, `shift`, `stepRot` | Combined rotation and relabeling, free, edge preserving | Correct | `act_eq_iter`: `act T j` is the j-th iterate of `twist t` |
| `StarLift.next`, `follows` | Cyclic successor of a block index | Correct; for d = 1 the successor changes block at once | `next_eq_succ`, `flat_hamCycle` |
| `StarLift.Balanced` | Covering, no repetition, adjacency with closure, and each color once per place across the blocks | Stronger than equal counts, and does not require length >= 3 | `flat_hamCycle` adds the length condition; counts come from `balanced_of_twist` |
| `StarLift.cyclicLift`, `Star.starLift` | The lift, under three hypotheses | CONDITIONAL. Never instantiated in the checkpoint | `starLift_balanced`; worker 4 proves the quotient lift used in the final theorem |
| `StarLift.totalAfterChange` | Integer arithmetic only | True, says nothing about a walk | Not used |
| `Star.identityBoard`, `untwisted`, `exchange`, `transposition`, `corrected` | The two basic twists | Correct; `corrected` needs m even | `exists_admissible` |
| `Star.Marked`, `normalize`, `transversal`, `actInj` | One normalized representative per orbit | Correct. No adjacency or walk is asserted | P63-04 |
| `Three.cycle` | Complete listing for n = 3 | Unconditional | `three_hamCycle`, `SmallCases` |
| `StarSmall.valid`, `certificate5`, `certificate6` | A numerical checker returns true: digits exchanged, no code repeated, equal counts, closed | Correct computation, but about numbers. It does not say that the codes are permutations or that all are visited | P63-02 `Certified.lean` |
| `Four.go`, `none12`, `first1..3`, `allStarts` | A bounded search from 0123 with budget 8 per leaf returns false | Correct computation. Completeness of the search and the free choice of start were missing. `none12` is not used by `allStarts` | P63-02 `NoFour.lean` |
| `Polygon.check`, `table` | The six path and polygon words for r = 4 | Correct computation for one start and three endpoints; transport was missing | P63-03 `LaceFour.lean`, `LaceBase.lean` |
| `Voltage.alt`, `changed`, `joined` | Alternating sums with one doubled term | True arithmetic; not derived from a cycle | Superseded by the voltage carried by `QCycle` in P63-04 |

## Definitions the final statements rest on
A reader needs only `Original.lean` and `OriginalSymmetry.lean` down to their "Translation" headings, plus `succ`, `plus`, `iter` and `fact` in `Interface.lean`. There a vertex is a bijection `Fin n -> Fin n`, a step exchanges positions 0 and i, a listing has length at least 3, has no repetition, contains every bijection, and its closing step is counted. No definition mentions the quotient, voltage, parity of the construction, or the desired conclusion.

## Convention notes
- `EdgeInvariant` and `Original.Invariant` allow reflections, so the necessity half of Theorem 3 assumes the weakest symmetry. The existence half proves a genuine shift.
- The sign is defined by counting inversions; `parity_mul` proves that it is a homomorphism.
- `exactFrequency` proves n (n-2)! uses for every balanced cycle, not only the constructed ones.
