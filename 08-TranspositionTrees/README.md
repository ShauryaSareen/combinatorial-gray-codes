# Balanced Hamilton cycles for transposition trees

[Shaurya Sareen](https://orcid.org/0009-0007-6564-8050) · 28 December 2026 · v1.0.0 · Unrefereed preprint

For every tree on n ≥ 3 positions, a cyclic listing of all permutations using each tree transposition equally often exists exactly when n ≠ 4. Each generator occurs n(n−2)! times including closure. This generalizes the existence results for [paths](https://doi.org/10.5281/zenodo.25618399) and [stars](https://doi.org/10.5281/zenodo.25647359). The extra star symmetry is a separate result.

- [Manuscript](paper/main.pdf) and [LaTeX](paper/main.tex). Run `pdflatex main.tex` twice in `paper/` with a TeX Live installation including Latin Modern.
- [Finite witnesses and verifier](https://doi.org/10.5281/zenodo.25705536). Extract the archive and enter the resulting `evidence/` folder.

## Getting the evidence

Download the complete [Zenodo archive](https://doi.org/10.5281/zenodo.25705536) and extract it, or run the following from this GitHub directory to assemble the same evidence file.

    cat parts/evidence.zip.* > evidence.zip
    echo '1411d5fe62016575625306dea5b79e2b3605906347310306cec3234d7372a15b  evidence.zip' | sha256sum -c -

## Reproduction

Use Linux with Bash, GNU coreutils, Python 3.12, g++ with C++20 support and GMP development headers. Allow several GB of RAM and four workers. No network or optimizer is needed.

```sh
sha256sum -c SHA256SUMS
bash replay.sh
```

The script prints the location of its fresh working directory and retains it for inspection. It compares regenerated logs, move streams and exact coefficients with the supplied outputs. It normalizes worker completion order and decompresses gzip streams for comparison. The final line should read `Replay complete`. The binary data files store moves and are never executed.

Section 8 maps the finite claims to their verifiers. The replay checks small tours, all 104 integer designs at ten, two period lifts, 281 universal five-site vectors, the tree census through order 16 and exact systems for larger orders. The second traversal implementation uses the same input witnesses. Above ten the verification concerns plans and reductions. The endpoint induction, residual maps, estimates and unbounded construction rely on the written argument. There is no proof-assistant certification of the full result.

## Contributions and licensing

Shaurya Sareen directed the research. AI systems contributed extensively to discovery, proof development, programming, testing and exposition. OpenAI Codex reconstructed the ordered-endpoint argument, tested the quota corrections, replayed the finite verification and prepared the release. See section 9 for scope and attribution.

The manuscript and evidence data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is distributed under the [MIT License](LICENSE-MIT).
