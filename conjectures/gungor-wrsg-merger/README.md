# Disproof of Güngör's WRSG Pairwise-Merger Conjecture (`gungor-wrsg-merger`)

## Problem & Primary Source
- **Source:** Murat Güngör, *On inclusion probabilities for weighted random sampling without replacement*, *Sigma Journal of Engineering and Natural Sciences* **42**(6) (2024), 1780–1785, DOI: https://doi.org/10.14744/sigma.2024.00134 (official DergiPark archive: https://dergipark.org.tr/en/pub/sigma/article/1592874; PDF mirror: https://dergipark.org.tr/en/download/article-file/4400947; §2, p. 1781).
- **Conjecture addressed:** In weighted random sampling of groups without replacement (WRSG) with oversized-group discarding, if two groups $j, k$ unite into group $l$ with size $n_l = n_j + n_k$ and weighted-average weight $w_l = (n_j w_j + n_k w_k)/(n_j + n_k)$, Güngör conjectured that for fixed $n/N$ and any non-uniting group $i$, the post-merger inclusion probability $p'_i$ tends to $p_i$ as $N \to \infty$.

## Result Summary
The conjecture is **false**, even when all weights are equal ($w_h \equiv 1$), all group sizes lie in $\{1, 2\}$, exact capacity fill occurs with probability $1$, and only a single pair of singletons merges per population:
- **Construction A (forced last slot, $\alpha = 1/3$):** With $3$ singletons and $3m$ pairs ($N = 6m+3$, $n = 2m+1 = N/3$), merging two singletons jumps $p_i \to 41/81$ to $p'_i = 1$, leaving a persistent gap $p'_i - p_i \to 40/81$.
- **Construction B (every rational $\alpha = a/b \in (0, 1)$, no forced inclusion):** With $4$ singletons and $(bm - 2)$ pairs ($N = 2bm$, $n = 2am = \alpha N$, $m \ge 2$), both $p_i$ and $p'_i$ lie strictly in $(0, 1)$, yet $p'_i - p_i \to 2\alpha^2(1-\alpha)^2 > 0$ (e.g., $1/8$ at $\alpha = 1/2$).

## Files & Integrity (SHA-256)
- `paper.tex` (`dbe4b83f60bf6fb24ff15acfd243f4276849e53c855b3cd25cd392b8bad81d15`) — Reviewed manuscript (byte-identical to the audited version).
- `verify.py` (`1b08004ff78639178a70970e10c7aca0eedc226af48cb99d1d1417e305636ef0`) — Standalone exact rational Python 3 verification script (standard library only).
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
Expected exit code `0`, confirming 50 odd-construction cases, 60 even-construction cases, all 190 singleton positive controls against Güngör eq. (3), and weighted-merger/failure controls via exact `fractions.Fraction` arithmetic.

## Scope & No-Priority Notice
These counterexamples refute Güngör's §2 conjecture as stated while explicitly noting they do not address modified draw rules, positive-density singleton hypotheses, or empirical accuracy on Türkiye's 2020 Hajj draw. A public literature search conducted on `2026-12-13` found no prior resolution (see `AUDIT.md`, noting adjacent prior art in Arnosti & Bonet 2022, `arXiv:2205.10942`, Footnote 7); no claim of priority is made.
