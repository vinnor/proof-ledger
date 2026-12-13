# Non-Diametrical Exceptions to the Grundy Packing Equality for Diameter-Three Graphs (`gozupek-grundy-64`)

## Problem & Primary Source
- **Source:** Didem Gözüpek and Iztok Peterin, *Grundy Packing Coloring of Graphs*, `arXiv:2409.00697v2` (19 Mar 2025, https://arxiv.org/pdf/2409.00697v2#page=14, §6 Problem 6.4, p. 14); published in *Discrete Applied Mathematics* **371** (2025), 17–30, DOI: https://doi.org/10.1016/j.dam.2025.03.024.
- **Target Question (final existential question of Problem 6.4 only):** Among graphs of diameter $3$, are there any exceptions to the equality $\Gamma_{\rho}(G) = |V(G)| - i(G) + 1$ besides diametrical graphs?

## Result Summary
Yes — there is an infinite family $G(t)$ ($t \ge 2$) of connected, non-diametrical graphs of diameter $3$ that fail the equality:
- $G(t)$ has $n = 3 + 6t$ vertices and $m = 6t^2 + 9t$ edges, with $\mathrm{rad}(G(t)) = 2$ and $\mathrm{diam}(G(t)) = 3$ (the three central vertices $c_1, c_2, c_3$ have eccentricity $2$, so $G(t)$ is not diametrical).
- $C = \{c_1, c_2, c_3\}$ is the unique maximal independent set of size $\le 3$, so $i(G(t)) = 3$.
- Directly from Gözüpek–Peterin's Algorithm 1 (and in exact agreement with Theorem 5.3), $\Gamma_{\rho}(G(t)) = n - 3 < n - 2 = |V(G(t))| - i(G(t)) + 1$.
- The smallest instance $G(2)$ has $15$ vertices, $42$ edges, $i(G(2)) = 3$, and $\Gamma_{\rho}(G(2)) = 12 < 13$.

## Files & Integrity (SHA-256)
- `paper.tex` (`7fb7b22da337935745fc355eb5023a88b4799a9f5c1cca1d3cc54ffc0eaa23c1`) — Reviewed manuscript (byte-identical to the audited version).
- `verify.py` (`e2d5a1b3fc988a363b949846cc886a79509754d6798597df3e0bfd9ec51ef7e1`) — Standalone Python 3 verification script (standard library only).
- `AUDIT.md` — Summary of mathematical, computational, LaTeX, and dated literature audit.

## Reproducibility: Build & Verification Commands

### Build PDF
`paper.tex` loads `\usepackage{fontspec}`, so compile with **LuaLaTeX** (or XeLaTeX), not `pdflatex`:
```bash
lualatex -interaction=nonstopmode paper.tex
```
*(Minor cosmetic note: `paper.tex` uses `\subsection` without a parent `\section`, numbering headings `0.1`–`0.5`.)*

### Run Computational Verification
```bash
python3 verify.py
```
Expected exit code `0`, reproducing exact histograms over all $n!$ vertex orderings for $P_4$, cube $Q_3$, undoubled $G(1)$, and witness $G(2)$ (`{10: 329792601600, 11: 841475174400, 12: 136406592000}`, $\Gamma_\rho = 12 < 13$).

## Scope & No-Priority Notice
This package answers solely the final existential question of Problem 6.4 without claiming a full classification of diameter-3 graphs, minimum order, or priority. A public literature search conducted on `2026-12-13` found no prior resolution (see `AUDIT.md`), but absence of public matches does not guarantee priority.
