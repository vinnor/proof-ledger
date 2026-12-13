# Proof of Büyükçolak–Kuenzel Conjecture 5.6: No Well-ve-Covered Graph with $\delta(G) \ge 3$ and $g(G) \ge 7$ (`well-ve-covered-girth-7`)

## Problem & Primary Source
- **Source:** Yasemin Büyükçolak and Kirsti Kuenzel, *Girth Bounds for Well-ve-Covered Graphs*, `arXiv:2612.08962v1` (5 December 2026, https://arxiv.org/pdf/2612.08962v1, §5 Conjecture 5.6, p. 20).
- **Conjecture 5.6:** There is no connected well-ve-covered graph $G$ with minimum degree $\delta(G) \ge 3$ and girth $g(G) = 7$.

## Result Summary
The manuscript proves a self-contained theorem resolving Conjecture 5.6 in the affirmative — in fact establishing that **no finite simple connected (or nonempty) well-ve-covered graph $G$ satisfies $\delta(G) \ge 3$ and $g(G) \ge 7$**:
- **Part I (§1–§6):** Taking a minimal independent ve-dominating set $D$ of maximum closed-neighborhood coverage $|N[D]|$, local swaps, simultaneous blocker deletion, paired 7-cycle analysis, active-center elimination, and simultaneous paired moves at multiply-covered neighbors of a hole prove that no uncovered vertex (hole) can exist and that $D$ must be an **efficient dominating set** of $G$.
- **Part II (§7–§11):** Decomposing $V(G)$ into closed-neighborhood blocks $B(d) = N[d]$ ($d \in D$), compatible two-arm and three-arm swaps force cubic saturated centers and three-arm coincidences. Eliminating repeated block triangles via a universal local rule and a five-block contradiction yields the final contradiction, since every two-arm swap from any center $d \in D$ forces a repeated triangle.

Consequently, the girth bound for connected well-ve-covered (and well-ve-dominated) graphs with $\delta(G) \ge 3$ improves from $7$ to $6$.

## Files & Integrity (SHA-256)
- `paper.tex` (`be837f573c073d78c048e2ae84012b940a441f068d9c186ce7b264d36d12d23b`) — Reviewed manuscript (byte-identical to the audited version).
- `verify.py` (`8e53d5ef7dc068be3533c96e5f4ca1a701ed3d1d288cc60401e53ae37eced4fa`) — Standalone Python 3 verification script (standard library only).
- `AUDIT.md` — Summary of dual-referee mathematical, computational, LaTeX, and dated literature audit.

## Reproducibility: Build & Verification Commands

### Build PDF
`paper.tex` loads `\usepackage{fontspec}`, so compile with **LuaLaTeX** (or XeLaTeX), not `pdflatex`:
```bash
lualatex -interaction=nonstopmode paper.tex
```
*(Minor cosmetic note: `paper.tex` uses `\subsection` without a parent `\section`, numbering headings `0.1`–`0.11`.)*

### Run Computational Verification
```bash
python3 verify.py
```
Expected exit code `0`, confirming $C_7$, $C_9$, the 24-vertex cubic girth-7 McGee graph (`{5: 32, 6: 528, 7: 304, 8: 26}`), and all $4428$ pair-compatibility assignments.

## Scope & No-Priority Notice
This package resolves Conjecture 5.6 (`g(G) = 7`, $\delta(G) \ge 3$, and indeed all $g(G) \ge 7, \delta(G) \ge 3$) independently of Conjecture 5.5 ($g(G) = 8, \delta(G) \ge 2$). A public literature search conducted on `2026-12-13` found no prior resolution of Conjecture 5.6. No claim of priority is made.
