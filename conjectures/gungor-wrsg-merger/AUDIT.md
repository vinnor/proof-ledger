# Publication Audit: `gungor-wrsg-merger`

This record summarizes AI-assisted review. The Python checks cover the specific computations described below. The general arguments are given in [the manuscript](paper.tex). No Lean formalization is included.

- **Audit Date:** `2026-12-13`
- **Decision:** `PASS`
- **Reviewed Artifact Integrity (SHA-256, LF line endings):**
  - `paper.tex`: `dbe4b83f60bf6fb24ff15acfd243f4276849e53c855b3cd25cd392b8bad81d15`
  - `verify.py`: `1b08004ff78639178a70970e10c7aca0eedc226af48cb99d1d1417e305636ef0`

## 1. Mathematical Approval Summary
- **Verdict:** Independent mathematical referee verdict **APPROVED**.
- **Model Fidelity:** Audited directly against Güngör (2024, pp. 1780–1782, eqs. (1)–(3)): selection proportional to group weight $w_h$, weighted-average merger $w_\ell = (n_j w_j + n_k w_k)/(n_j + n_k)$, and automatic discarding of oversized groups ($n_h > r$). Both Construction A (limiting gap $40/81$ at $\alpha = 1/3$) and Construction B (limiting gap $2\alpha^2(1-\alpha)^2 > 0$ for every rational $\alpha \in (0, 1)$, $0 < p_i, p'_i < 1$) satisfy exact capacity fill with probability $1$ and strictly refute the §2 Conjecture.

## 2. Computational & Adversarial Verification
- **`verify.py` (Python 3 stdlib, exact `Fraction` arithmetic):** Audited line-by-line before execution; isolated execution exits with code `0` (`PASS: odd 50; even 60; singleton 190; weighted merger and failure controls.`).
- **Independent Adversarial Suite:** Literal round-by-round bitmask WRSG (no symmetry reduction) confirmed exact rational equality of `discard`, `skip_on_draw`, and Güngör eqs. (1)–(3) for $3 \le N \le 9, 1 \le n \le N-2$ (while `stop_on_oversize` strictly disagrees); confirmed Construction A ($m=1,2,3$), Construction B (10 cases including tight boundary $a=1,b=2,m=2$), unequal-weight control ($10167/49280$ and $41/104$), and 20,000-trial literal Monte Carlo simulations at $m = 500$.

## 3. LaTeX Build Verification & Non-Blocking Notes
- **`lualatex -interaction=nonstopmode paper.tex`:** Exit code `0`, clean 4-page PDF, zero errors, zero missing glyphs.
- **Engine requirement:** Line 2 loads `\usepackage{fontspec}`, so `lualatex` or `xelatex` is required (not `pdflatex`).
- **Cosmetic note (non-blocking):** `\subsection` without a parent `\section` numbers headings `0.1`–`0.5`. Kept byte-identical to the reviewed artifact.
- **Source URL note:** On `2026-12-13`, `https://sigma.yildiz.edu.tr/storage/upload/pdfs/1732863889-en.pdf` timed out (HTTP 503); the identical official published PDF is archived on DergiPark (`https://dergipark.org.tr/en/pub/sigma/article/1592874`, PDF `https://dergipark.org.tr/en/download/article-file/4400947`).

## 4. Literature Status (`2026-12-13`) & Adjacent References
- **Verdict:** `NO_PRIOR_SOLUTION_FOUND` across Crossref, DergiPark, OpenAlex, Semantic Scholar, arXiv, zbMATH Open, Zenodo, and Google Search as of `2026-12-13`.
- **Key Context for Publication:** Cite **N. Arnosti & C. Bonet (2022)**, *Lotteries for Shared Experiences*, ACM EC 2022 / `arXiv:2205.10942` (Footnote 7, p. 8), which independently observed the unweighted odd-quota / one-singleton / many-couples capacity-skipping parity anomaly (though without heterogeneous weights or Güngör's pairwise-merger conjecture).
- **No-Priority Disclaimer:** Public search through `2026-12-13` found no prior resolution; this audit makes no claim of priority.
