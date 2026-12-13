# Counterexample Family to Deniz's Conjecture on Well-Covered Square Graphs (`deniz-square-gap`)

## Problem & Primary Source
- **Source:** Zakir Deniz, *On the well-coveredness of square graphs*, *Communications Faculty of Sciences University of Ankara Series A1 Mathematics and Statistics* **71**(2) (2022), 490–501, DOI: https://doi.org/10.31801/cfsuasmas.910947 (PDF: https://dergipark.org.tr/en/download/article-file/1689600#page=11, §5, p. 500).
- **Conjecture addressed:** For a connected graph $G$ whose square $G^2$ is well-covered with $\alpha(G) = \alpha(G^2) + 1$, Deniz conjectured that for every non-simplicial vertex $v \in V(G)$, $G - N_{G^2}[v]$ consists of a unique complete graph, equivalently $\alpha(G^2) = 2$.

## Result Summary
For every integer $t \ge 3$, the $3t$-vertex connected simple graph $G_t$ formed by attaching a pendant $P_2$ arm ($c_i - b_i - \ell_i$) to each vertex $c_i$ of a $t$-clique $K_t$ satisfies:
- $G_t^2$ is connected, well-covered, and noncomplete,
- $\alpha(G_t) = t + 1$ and $\alpha(G_t^2) = t$ (so $\alpha(G_t) = \alpha(G_t^2) + 1$, while $\alpha(G_t^2) = t \ge 3 \neq 2$),
- $G_t^2$ has exactly $2^t + t$ maximal independent sets, all of cardinality $t$,
- For every non-simplicial vertex $v \in \{c_1,\dots,c_t, b_1,\dots,b_t\}$, $G_t - N_{G_t^2}[v]$ has $t - 1 \ge 2$ complete-graph components ($(t-1)K_1$ for $c_i$ and $(t-1)K_2$ for $b_i$).

This completely refutes both the global and local formulations of Deniz's conjecture for all $t \ge 3$ while ruling out the trivial $G^2$-complete case ($\alpha(G^2) = 1$). The smallest member $G_3$ has $9$ vertices and $9$ edges.

## Files & Integrity (SHA-256)
- `paper.tex` (`879f8a65c6704f5597b70f702f20bf26908ef5049fd8ef78c3b0d62e6d4a7fcc`) — Reviewed manuscript (byte-identical to the audited version).
- `verify.py` (`20b8864e4dd465d2e693057cecb85dcd824d12a6c3b76d434d8a8fe470cbdd28`) — Standalone Python 3 verification script (standard library only).
- `AUDIT.md` — Summary of mathematical, computational, LaTeX, and dated literature audit.

## Reproducibility: Build & Verification Commands

### Build PDF
`paper.tex` loads `\usepackage{fontspec}`, so compile with **LuaLaTeX** (or XeLaTeX), not `pdflatex`:
```bash
lualatex -interaction=nonstopmode paper.tex
```
*(Minor cosmetic note: line 43 of the archived reviewed `paper.tex` contains `2\^{}t` in text mode; this does not affect mathematical correctness or compilation.)*

### Run Computational Verification
```bash
python3 verify.py
```
Expected exit code `0`, confirming exact subsets for $t = 1, \dots, 5$, the 11 maximal independent sets of $G_3^2$, all local remainders $G_t - N_{G_t^2}[v]$, and both negative controls.

## Scope & No-Priority Notice
This package provides a self-contained disproof of Deniz (2022, §5, p. 500) without claiming classification of all counterexamples or priority. A public literature search conducted on `2026-12-13` found no prior resolution (see `AUDIT.md`), but absence of public matches does not guarantee priority.
