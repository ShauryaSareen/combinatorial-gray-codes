# Register of remaining obligations

**Status: A. Unconditional main and stronger theorems kernel-verified.**

## Mathematical and formal obligations
None is open for the stated theorems.

## Parts of the request that were replaced, not completed as described
Sections 3 and 4 of Round08-Star.pdf were replaced by a single directly written quotient cycle. As a result these items of Workstreams 5 to 7 are **not formalized as described**:
- the cycles on U and V, their alternating matchings and the assignment of polygons to layers;
- the count of k-2 selected edges and the special treatment of n = 7;
- polygon rerouting and the simultaneous layer insertion based on it;
- the cross-join (deletion and reconnection) and its two orientations;
- the link from that construction to `Voltage.joined`;
- the relabeling within U that keeps 3 fixed, and the condition w2 != t(3).

The final theorems do not need them. The new construction writes down one closed walk through the quotient, proves in Lean that it visits every quotient vertex once, and computes its total rotation as +1 from the steps of the walk itself. It works for every admissible t without a distinguished letter 3. No defect was found in the old Sections 3 and 4; their formal status is simply unproved.

`Star.starLift` is not used by the final theorems either. `voltLift` replaces it, because the quotient walk uses shifted representatives. `SourceBridge.lean` still relates `starLift` to the shared definitions.

Lemma 2 is proved in full, including the supported polygons, although the new construction uses only the case with no requests.

## Limits of the evidence
1. **No independent checker.** The replay uses Lean's own kernel, in two separate fresh builds. No second, independently written proof checker has been run.
2. **No outside review.** The supplied work was reviewed again using OpenAI Codex. No outside human review is recorded.
3. **Bounded literature search.** No earlier solution was found, which does not prove priority. Chang 2016 (doi 10.14801/jkiit.2016.14.6.111) was read only as an abstract. The follow-up GitHub search covered repository names and descriptions only. Two Ars Combinatoria papers (Slater, Tchuente) are cited as the survey reports them.

