# Publication Audit: `deniz-square-gap`

This record summarizes AI-assisted review. The Python checks cover the specific computations described below. The general arguments are given in [the manuscript](paper.tex). No Lean formalization is included.

- **Audit Date:** `2026-12-13`
- **Decision:** `PASS`
- **Reviewed Artifact Integrity (SHA-256, LF line endings):**
  - `paper.tex`: `879f8a65c6704f5597b70f702f20bf26908ef5049fd8ef78c3b0d62e6d4a7fcc`
  - `verify.py`: `20b8864e4dd465d2e693057cecb85dcd824d12a6c3b76d434d8a8fe470cbdd28`

## 1. Mathematical Approval Summary
- **Verdict:** Independent mathematical referee verdict **APPROVED**.
- **Scope & Fidelity:** Directly and completely refutes Zakir Deniz's §5 (p. 500) conjecture (*Commun. Fac. Sci. Univ. Ank. Ser. A1 Math. Stat.* **71**(2), 2022, DOI `10.31801/cfsuasmas.910947`) in both its global ($\alpha(G^2)=2$) and local ($G - N_{G^2}[v]$ is a unique complete graph) forms via the infinite family $G_t$ ($t \ge 3$), while explicitly avoiding the trivial $G^2$-complete case ($\alpha(G^2)=1$).
- **Self-Containment:** Every claim ($\alpha(G_t)=t+1$, well-coveredness and $\alpha(G_t^2)=t$, exact $2^t+t$ maximal independent sets, and exact $(t-1)$-clique remainders for every non-simplicial vertex) is proved from first principles without relying on external theorems from Deniz §4.

## 2. Computational & Adversarial Verification
- **`verify.py` (Python 3 stdlib only):** Audited line-by-line before execution; isolated execution exits with code `0`, confirming $t=1,\dots,5$, exact 11 maximal independent sets at $t=3$, local remainders, and both negative controls (deleting leaf `8` breaks well-coveredness of $G^2$; deleting core edge `(0,1)` widens the gap to 2).
- **Independent Adversarial Suite:** Verified via independent BFS + Bron–Kerbosch through $t = 8$ ($n = 24$, $264$ MIS); verified boundary graphs ($P_3, C_4, C_5, P_6, C_7, C_{10}$); exhaustively verified that **no** connected counterexample with $\alpha(G^2) \ge 3$ exists on $n \le 8$ vertices, confirming $G_3$ ($n = 9$) has minimum order.

## 3. LaTeX Build Verification & Non-Blocking Notes
- **`lualatex -interaction=nonstopmode paper.tex`:** Exit code `0`, clean 2-page PDF, zero missing glyphs.
- **Engine requirement:** Line 2 uses `\usepackage{fontspec}`, so `pdflatex` is unsupported without editing the preamble; `lualatex` or `xelatex` is required for the archived reviewed version.
- **Cosmetic notes (non-blocking):** Line 43 contains `2\^{}t` in text mode (renders as `2ˆt`) and says "the maximal sets in $G^2$". Kept byte-identical to the reviewed artifact.

## 4. Literature Status (`2026-12-13`) & Adjacent References
- **Verdict:** `NO_PRIOR_SOLUTION_FOUND` across Crossref, DergiPark, OpenAlex, Semantic Scholar, zbMATH Open, arXiv, TR Dizin, Palomar Registry, and Google Search as of `2026-12-13`.
- **Key Context for Publication:**
  - Sole independent paper citing Deniz (2022): M. H. Pham & T. Vu, *On graphs whose powers are well-covered*, `arXiv:2610.09300` (Oct 2026), citing only Deniz's bipartite Theorem 5.
  - Uncited prior characterization of the hypothesis $\alpha(G) = \alpha(G^2) + 1$ (written $\rho(G) + 1 = \alpha(G)$): D. A. Mojdeh, B. Samadi & I. G. Yero, *Discuss. Math. Graph Theory* **42**(2) (2022), 333–348, https://doi.org/10.7151/dmgt.2262 (Theorem 11), which does not consider well-coveredness of $G^2$. Authors preparing a journal submission should cite Mojdeh–Samadi–Yero (2022) for completeness.
- **No-Priority Disclaimer:** Public search through `2026-12-13` found no prior resolution; this audit makes no claim of priority.
