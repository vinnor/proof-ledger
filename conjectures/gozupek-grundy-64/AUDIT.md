# Publication Audit: `gozupek-grundy-64`

This record summarizes AI-assisted review. The Python checks cover the specific computations described below. The general arguments are given in [the manuscript](paper.tex). No Lean formalization is included.

- **Audit Date:** `2026-12-13`
- **Decision:** `PASS`
- **Reviewed Artifact Integrity (SHA-256, LF line endings):**
  - `paper.tex`: `7fb7b22da337935745fc355eb5023a88b4799a9f5c1cca1d3cc54ffc0eaa23c1`
  - `verify.py`: `e2d5a1b3fc988a363b949846cc886a79509754d6798597df3e0bfd9ec51ef7e1`

## 1. Mathematical Approval Summary
- **Verdict:** Independent mathematical referee verdict **APPROVED**.
- **Scope & Fidelity:** Strictly and completely resolves the final existential question of Gözüpek–Peterin (`arXiv:2409.00697v2`, §6 Problem 6.4, p. 14; *Discrete Appl. Math.* **371**, 2025, 17–30, DOI `10.1016/j.dam.2025.03.024`) via the infinite non-diametrical diameter-3 family $G(t)$ ($t \ge 2$), with smallest member $G(2)$ ($n = 15, m = 42, \mathrm{rad} = 2, \mathrm{diam} = 3, i(G) = 3, \Gamma_\rho(G) = 12 < 13$).
- **Definition Equivalence:** Confirmed strict equivalence between Algorithm 1 (first-fit over vertex permutations), the alternative Grundy packing description (p. 4), and Theorem 5.3. `paper.tex` proves its bounds directly from Algorithm 1 without treating Theorem 5.3 as a black box.

## 2. Computational & Adversarial Verification
- **`verify.py` (Python 3 stdlib only):** Audited line-by-line before execution; isolated execution exits with code `0` (2.41 s), confirming $P_4$, cube $Q_3$, undoubled $G(1)$ ($\Gamma_\rho = 8 = n-i+1$), and witness $G(2)$ ($\Gamma_\rho = 12 < 13$) with exact $15!$ histogram `{10: 329792601600, 11: 841475174400, 12: 136406592000}`.
- **Independent Adversarial Suite:** Rebuilt $G(t)$ from prose for $t \in \{1, 2, 3, 4\}$ with Floyd–Warshall APSP and Bron–Kerbosch / brute-force $2^{15}$ subset enumeration; ran an independent exact $15!$ DP **without** twin-symmetry reduction (393,613 reachable states) reproducing the identical histogram (sum $= 15!$, zero orders hitting 13); ran 200,000 random permutations through literal Algorithm 1 (max 12, $z$-scores within $[-0.79, +1.62]$).

## 3. LaTeX Build Verification & Non-Blocking Notes
- **`lualatex -interaction=nonstopmode paper.tex`:** Exit code `0`, clean 3-page PDF, zero missing glyphs.
- **Engine requirement:** Line 2 loads `\usepackage{fontspec}`, so `lualatex` or `xelatex` is required (not `pdflatex`).
- **Cosmetic note (non-blocking):** `\subsection` without a parent `\section` numbers headings `0.1`–`0.5`. Kept byte-identical to the reviewed artifact.

## 4. Literature Status (`2026-12-13`)
- **Verdict:** `NO_PRIOR_SOLUTION_FOUND` across arXiv, Crossref, OpenAlex, Semantic Scholar, OpenCitations, zbMATH Open, and Google Search as of `2026-12-13`.
- **Citing Works Checked:** All 5 indexed citing papers (`arXiv:2505.06099`, `2505.17369`, `2507.06730`, `2508.08691`, `2609.10107`) were inspected in full; none addresses $\Gamma_\rho(G)$ or Problem 6.4.
- **No-Priority Disclaimer:** Public search through `2026-12-13` found no prior resolution; this audit makes no claim of priority.
