# Review of the revised P63 package, 26 December 2026

**Status A.** All 49 modules passed staged replay. The 1,994 replayed declarations include 1,502 theorems counting auxiliaries. Twenty-six compiler recursion helpers were excluded. The checks found no additional axioms.
## What was checked

The supplied manuscript matched the copy in the handoff byte for byte. The handoff manifest was checked before making changes. The authorship and AI disclosures in the paper and docs describe the history. This is a further internal AI-assisted review. It is neither expert peer review nor an independent implementation of the kernel.

The original 48 modules were built in a fresh directory from Lean source alone. The new module SixOriginal was compiled against that build. The reviewed source files are byte-identical to the sources used for the checks. The extra theorem transfers the supplied n ≥ 6 board result to ordinary permutations using the two conversion directions already used for n ≥ 7. No claim below uses the finite tests as an inference for arbitrary n.

## Adversarial checks

- **Wrong graph or closure.** The definition of CyclicListing requires all and only bijections of Fin n, each exactly once. StarStep swaps only positions zero and a nonzero position. The last step uses modular successor. Frequency counts every index including the last. The factorial recursion and the zero and successor clauses for iteration are the usual ones. The independent unfolded statements in audit/AuditStatements.lean compiled again.
- **Empty or weakened obstruction.** For four letters the start is normalized by relabeling the letters. Distinctness, coverage and equal use force length 24 with eight occurrences per leaf. The theorem go_complete sends every hypothetical balanced walk to a successful search. The three first-step branches all evaluate to false. Only this direction of search correctness is needed for exclusion. The proof does not classify all unsuccessful partial walks.
- **Odd parity and exceptional orbits.** The sign of the combined action is checked with inversion parity. The fixed markers guarantee freeness even when one occupies the center. The symmetry proposition permits reversals of the cyclic order. The necessity proof excludes reflections by order, rather than assuming the symmetry preserves orientation. The new statement retains two fixed letters and the power hypothesis. No unrestricted classification of relabelings is claimed.
- **Disconnected quotient.** The new proof constructs one quotient cycle directly. It avoids the previous two-cycle splice entirely. The proof checks the starting index, both short-arc regimes, disjoint layer coverage, the final edge and the net shift +1. In the smallest direct construction k = 4 the path allocation bound k! ≥ 12k−24 holds with equality. The stronger polygon support statement is independently proved and is unnecessary for this cycle.
- **Computational cross-checks.** The print checks reproduce all twelve possible odd endpoints for the normalized four-letter lemma, the distribution of the 36 rooted oriented four-letter cycles, and the complete small symmetry blocks. The separate randomized implementation verified 60 lifts at seven letters and one at eight. Both short-arc regimes occurred at seven. See logs/review-checks.log. The original audit logs cover additional tests.

## Reproduction and limits

Use bash lean/verify.sh. The build can be limited with JOBS=1. The revised driver runs one replay process at a time because simultaneous large reductions and long-lived batch processes exceeded available memory during the review. The fresh review used separate invocations with the same sources and replay driver. The revised orchestration script was smoke-tested on three modules (logs/driver-smoke.log). logs/review-replay.log collects one successful replay per module. The first interrupted parallel replay is retained in logs/parallel-attempt.log. The lean-verify.log and original-checkpoint.log files describe prior stages. The checksums in logs/SHA256SUMS-lean are relative to lean/. The supplementary Python runner now propagates individual failures.

The replay checks theorem dependencies and rejects new axioms. Compiler-generated unsafe recursion helpers are excluded and identical shared declarations are counted separately. The scope of the result is mathematical correctness of the exported statements under the standard Lean kernel. No external publication or priority is implied. See LITERATURE.md and OBLIGATIONS.md for outstanding publication decisions.

## Editorial changes

The abstract now gives the lower bound and both hypotheses on the letter permutation. The prose proof supplies an elementary overlap count in place of the finite check for ordering four letters. Lean retains its finite proof of that step. The formal-verification table identifies the new permutation theorem and the record for Chang gives the page range. The current PDF was compiled twice from the included LaTeX and checked for unresolved references. See LICENSE.md for the applicable licenses and CITATION.cff for the preprint citation.
