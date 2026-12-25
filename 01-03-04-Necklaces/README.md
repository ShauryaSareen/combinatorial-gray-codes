# Unit-step Gray paths and cycles for necklaces

Shaurya Sareen · Independent Researcher, New Delhi, India · 25 December 2026

Preprint v1.0. Open [paper/main.pdf](paper/main.pdf) for the manuscript. This combines the odd binary path, the all-alphabet classification and the three widest bands. The companion on rotations and deletions is independent of this proof.

## Reproduce locally

* [Exact.lean](proof/Exact.lean) assembles the small cases, band statements and lifts. [Printed statements and axioms](logs/audit.txt) include the underlying definitions. The [proof map](FORMAL.md) explains the distinction between a quotient cycle and a closed word sequence.
* Use Lean **4.26.0**, Std only, the bundled leanc compiler, Python 3.10+, Bash 4+ and GNU Make. Run **bash verify.sh** from this directory. It builds in a temporary directory, checks the axiom reports, replays the declarations in stages, and compares the exported run lists byte for byte. No precompiled objects or network access are required once that version of Lean is installed. The finite certificates are memory intensive. Use a single job and allow substantial time. Avoid running another Lean job at the same time.
* Run **bash checks/run.sh** with Python 3.10 or newer and assertions enabled. It compares five test outputs with the packaged logs. No external Python modules are needed. [cycle_lift.py](checks/cycle_lift.py) constructs threshold cycles and tests the actual closing shift on raw words. [bands.py](checks/bands.py) reads the supplied small witnesses, rebuilds paths and pivots and uses [board.txt](checks/board.txt) exported from the Lean definitions for the larger third bands. These tests cross-check the formal work. They do not prove parameterized statements by sampling.
* Run **bash paper/build.sh** with pdfLaTeX, BibTeX, Latin Modern, AMS, geometry, microtype, fancyhdr, booktabs, xcolor and hyperref. The generated bibliography and PDF are included. Restoring the same source date does not ensure identical bytes across TeX distributions.
* Verify the distribution with **sha256sum -c SHA256SUMS** before regeneration.

## Provenance and reuse

The binary order follows Degni and Drisko. The paper credits subsequent adjacency proofs, the prime application, the conjectures and the pivot idea. [Source fingerprints](logs/sources.txt) give selected URLs, byte lengths and SHA-256 values. The source assembly preserves original module identifiers for traceability. It shares the alphabet and band sources only once, distinguishes the local helper in BinaryBridge and includes the later third-band work. The exact small orders and explicit applications are in Exact.lean. The replay driver adapts Lean 4.26.0 replay machinery under the Apache 2.0 license included in proof/LEAN-LICENSE. The manuscript is CC BY 4.0 and the original code is MIT. See LICENSE.md for scope. See the article for disclosure of computational assistance.
