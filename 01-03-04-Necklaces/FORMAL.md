# Manuscript to Lean correspondence

Start with [InspectExact.lean](proof/InspectExact.lean) for expanded predicates and [Exact.lean](proof/Exact.lean) for the combined endpoints. The formal dependency order and manuscript exposition differ. Ordinary paths follow by binary and alphabet inductions. These supply the internal paths used in the more general lift.

| Claim | Proof entry | Interpretation |
|---|---|---|
| Odd binary listing | DD.propertyS | Literal Hamming-one list from the two constants, one representative per orbit, plus the support condition. DD.Code uses canonical representatives for coverage. |
| All alphabets | W1.literal_classification | Fin n → Fin b digits. For n positive and b ≥ 2, existence is equivalent to odd n or n=b=2. SameNecklace is rotation alone. UnitChange is a difference of exactly one with no wraparound. |
| Endpoint strengthening | W1.constructive | Tour has specified ends. Rise imposes increases at constants. The weaker path predicate in the iff statement is not used to infer this strengthening. |
| Corner and interface tests | W1.corner_iff, W1.interface_iff | Simultaneous rotation on active blocks and feasibility of invariant boundary corners. Necessity applies to the specified corners. |
| General lifts | Exact.pathLift, Exact.cycleLift | plainAll supplies the ordinary path inputs of the internal transfer theorems. The oriented binary input and alphabet constraints remain explicit. On paths Rise follows from the forced orientation of the two binary constants. On cycles the same parameter a occurs on both sides. Ring imposes orbit coverage, pairwise inequivalence, length at least three, and a final unit step to the shifted start. |
| Widest three binary bands | Exact.binaryBands | Odd n ≥ 5, 1 ≤ r ≤ 3, 2r < n. DD.Spans includes periodic classes. FineBand enforces adjacency including closure with a condition at each spaced end with a nontrivial period. The singleton needs no separate check because weight zero is outside the band. |
| Third band | W1.fine_third, W1.fine_three | Kernel reductions at 7, 9, 11, 13, 15 and a uniform proof from 17. Board4.valid proves degree and placement. Board4.linked proves connectivity in the union with switch options. fine_from_switches makes the simultaneous choices and returns one cycle. |
| Threshold bands | Exact.thresholdBands, Exact.everyBase | For p zero or odd and q odd, digits are 0 through p+q+1. The function side marks values greater than p. BandW bounds the count of such positions. For every b ≥ 3 the latter theorem picks p=0 for odd b and p=1 for even b. The closing rotation need not equal zero. |

## Limits

The interval calculation, the explanatory chain-length count, digit reversal and the divisor corollary are written deductions. The lifted middle band beyond the first three uses the cited binary middle-band theorem. These are not additional formal endpoints. The paper does not settle the one-bit band problem at all widths.

## Recheck method

The 220 compilation targets include a Base module importing Std. The proof build used a new directory and no imported project binaries. Interrupted memory-intensive jobs were rerun individually. The build log is a post-build inventory. The source scan over the proof modules excludes placeholders, custom axioms, native decision and unsafe or partial definitions. The axiom report checks 17 statements.

The replay tool is a separate metaprogram. It orders declarations by their dependencies, invokes the kernel directly, compares generated constructors and recursors, and checks types and named endpoints. This avoids an elaborator name-table clash between private helper equations. Compiler-generated unsafe recursion helpers are excluded. A one-process attempt exhausted memory. The staged version first replays the general development and the certificate data above Std, then replays the 18 length-15 batches separately over the checked data and finally the assembled result above the union. This uses the same Lean kernel implementation and does not constitute external peer review.

The stage line in the replay log names the imported baseline. The generic footer refers to declarations above Std. For each later stage its count includes only declarations newly replayed in that stage. Run **python3 checks/replay_audit.py** to reconcile stage names, build dependencies and declaration totals. The optional one-process driver ReplayExact.lean is retained solely for higher-memory environments. The default verifier uses ReplayChunks.lean.

For Fine15P9 through Fine15P17 an entire batch could still exceed available memory. ReplayShards.lean partitions batches 9–11 into three disjoint sets. ReplaySingles.lean uses six sets for batches 12–17, keeping each auxiliary proof with its theorem. Each set is checked over Fine15Data. The log records the selected names and total available in that module. The audit verifies that the union of unique checked names has the full cardinality and includes every named source theorem. The final assembly imports all 18 batches and replays the newly introduced declarations of Fine15, SmallThird and Exact.

In the final three source modules (Fine15P15 through Fine15P17), the reductions for validAt starting at 1900, 2000 and 2100 were subdivided once more. The first two ranges have 100 entries each and the last has 74. Separate subproofs and an inductive concatenation lemma recover exactly the original ranges. The cycle data are unchanged. These modules and their dependents were rebuilt before the final replay. For the largest late stages the replay driver is compiled with leanc to reduce the driver's memory overhead. The certificate proofs themselves are ordinary terms checked through addDeclCore. No native evaluation axiom is used.
