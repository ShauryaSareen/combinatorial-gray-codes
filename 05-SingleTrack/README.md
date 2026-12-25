# Optimal binary single-track Gray codes at odd prime powers

Shaurya Sareen · Independent Researcher, New Delhi, India · [ORCID](https://orcid.org/0009-0007-6564-8050)  
25 December 2026 · Version 0.3.0 · Unrefereed preprint

For an odd prime $p$ and $n=p^e$ with $e\ge 2$, the largest possible period is $2^n-2^{n/p}$. The heads can be placed arbitrarily. At equality the missing words are exactly those constant on each of the groups of equally spaced heads. The full-period binary necklaces admit a one-bit tour for each prescribed closing rotation. The order can depend on the rotation.

## Verification

Use Lean 4.26.0 with Std, Bash, GNU Make and standard Unix tools. Run from this directory.

```sh
sha256sum -c SHA256SUMS
bash verify.sh
```

The script builds in a fresh directory. Set JOBS=1 to run sequentially. The kernel replay imports Plain and checks the safe declarations above Foundation06, which imports Std. The log includes 2,439 safe declarations, including 2,024 theorem declarations with helpers. Fourteen compiler-generated unsafe or partial declarations are excluded from replay. The main results use only propositional extensionality, classical choice and quotient soundness. This is a replay with Lean's own kernel. It does not certify the exposition or establish historical priority.

| Statement | Entry point |
|---|---|
| Maximum period | [PrimeTracks.optimum](lean/Main.lean) |
| Maximum in terms of an integer-indexed periodic track | [Plain.plain_optimum](lean/Plain.lean) |
| Equality structure | [PrimeTracks.rigid](lean/Equality.lean) |
| Every offset | [PrimeTracks.everyTour](lean/Main.lean) |
| Prescribed edge and general assembly | [Assemble.keeps and Assemble.every_tour](lean/Final.lean) |

Lean writes the length as p^k times p, so k is one less than e. The nine-bit case uses an explicit certificate. For larger lengths the proof grows a cycle of blocks while reserving edges for missing contacts. The construction preserves a chosen edge, allowing the final rotation to be prescribed.

The supplemental folder contains separate finite checks at 25 and 27 and their earlier output. Run bash supplemental/witnesses.sh with a C++17 compiler and Python 3. The general proof does not rely on these two experiments. The ZIP supplies the verification sources. The manuscript PDF is deposited separately.

## Contributions and reuse

Shaurya Sareen directed the research and chose the questions and verification goals. OpenAI Codex and Anthropic Claude contributed extensively to discovery, criticism, formalization and drafting. Codex reconstructed the arguments, developed the multiplier proof, extended the formalization and ran checks. Claude developed the current existence argument in Sections 4 and 5, completed the formalization and revised the paper. See the manuscript for attribution to earlier research.

The manuscript and documentation use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code uses the [MIT License](LICENSE-MIT.txt).
