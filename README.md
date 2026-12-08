# Doubled Logarithmic and Improved Five-Agent Inapproximability Bounds for Maximin Share Allocations

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24934456.svg)](https://doi.org/10.5281/zenodo.24934456)

Yuanhongde Wang · December 7, 2026 · cs.GT · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[Read the paper](paper/main.pdf) · [End-to-end Lean 4 audit](lean/END_TO_END_AUDIT.md) · [Lean 4 proof](lean/EndToEnd.lean) · [TeX source](paper/main.tex) · [Build status](BUILD_STATUS.txt)

> **End-to-End Lean 4.33.1 + Mathlib Verification:** [EndToEnd.lean](lean/EndToEnd.lean) (`2,342` lines, `148` axiom-checked theorems) formalizes additive valuations, complete allocations, and `goodsMMS`/`choresMMS`, proving **all 6 numbered results** (Theorem 1 for all $n \ge 1026$, Theorem 2 exact 5-agent ratios $67/68$ and $74/73$, Lemmas 3–5, and Proposition 6) with `-DwarningAsError=true`, zero `sorry`, and standard axioms only. See [END_TO_END_AUDIT.md](lean/END_TO_END_AUDIT.md) and [end_to_end_verification.log](lean/end_to_end_verification.log).

For every $n\ge1026$, two-type additive instances with exactly $4n$ items force some agent to receive at most $1-1/(48\log_2 n)$ of her goods MMS, or, in a separate instance, to incur at least $1+1/(48\log_2 n)$ times her chores MMS. This doubles the prior explicit coefficient. Its optimal value over all additive constructions remains open. [Feige and Grinberg, §3](https://arxiv.org/html/2612.06238v1#S3)

| Five agents, 18 items | Individual MMS | Best simultaneous allocation | Optimal instance ratio |
| --- | ---: | ---: | ---: |
| Goods | 136 | Minimum value 134 | 67/68 |
| Chores | 511 | Maximum cost 518 | 74/73 |

The goods shortfall increases from $1/230$ to $1/68$, a factor of $115/34$. Both ratios are exact on the displayed instances. The worst-case ratios over all five-agent instances remain open. [Feige, Sapir and Tauber, Theorem 14](https://arxiv.org/html/2104.04977v2#S3)

## Reproduce the checks

Run the following from the repository root in Bash. The Python verifier requires Python 3.10 or newer and uses the standard library.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

An empty diff confirms the recorded output. The verifier checks the allocations attaining both endpoints and enumerates all 8,192 bundle vectors to exclude the next integer threshold on each instance. It also checks the older five-agent comparisons and both level partitions on 176 inventories, including partial terminal levels and every dummy count. The paper proves rigidity and the obstruction for arbitrary allocations at every $n\ge1026$. [Verifier](scripts/verify.py) · [Expected output](scripts/results.txt)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The command below uses the prebuilt environment for this repository. On another machine, substitute the path of an equivalent Mathlib project after `--dir`.

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean -DwarningAsError=true lean/EndToEnd.lean
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/MmsInapproximability.lean
```

The standalone [end-to-end formalization](lean/EndToEnd.lean) (`2,342` lines, `148` theorems) proves all numbered results from raw additive valuations and complete allocations (see [audit](lean/END_TO_END_AUDIT.md) and [verification log](lean/end_to_end_verification.log)); the earlier algebraic certificate file [MmsInapproximability.lean](lean/MmsInapproximability.lean) and [log](lean/verification.log) verify scalar depth and five-agent arithmetic.

Rebuild the manuscript with pdfLaTeX and BibTeX.

```bash
(cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The small generated bibliography, cross-reference and bookmark files are included so that the first pdfLaTeX pass in a fresh checkout resolves references as well. BibTeX regenerates the bibliography from [references.bib](paper/references.bib).

## Citation and licensing

Use the preprint citation in [CITATION.cff](CITATION.cff) (Zenodo DOI: [`10.5281/zenodo.24934456`](https://doi.org/10.5281/zenodo.24934456)).

- The manuscript and its sources in `paper/` are © 2026 Yuanhongde Wang and licensed under [CC BY 4.0](paper/LICENSE).
- The verification software and accompanying software documentation are licensed under the [MIT License](LICENSE).
