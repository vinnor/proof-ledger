# Publication Audit: `well-ve-covered-girth-7`

This record summarizes AI-assisted review. The Python checks cover the specific computations described below. The general arguments are given in [the manuscript](paper.tex). No Lean formalization is included.

- **Audit Date:** `2026-12-13`
- **Decision:** `PASS`
- **Reviewed Artifact Integrity (SHA-256, LF line endings):**
  - `paper.tex`: `be837f573c073d78c048e2ae84012b940a441f068d9c186ce7b264d36d12d23b`
  - `verify.py`: `8e53d5ef7dc068be3533c96e5f4ca1a701ed3d1d288cc60401e53ae37eced4fa`

## 1. Dual Independent Mathematical Approval Summary
- **Verdict:** **APPROVED independently by TWO completely isolated adversarial mathematical referees.**
- **Scope & Fidelity:** Completely and self-containedly resolves Büyükçolak–Kuenzel Conjecture 5.6 (`arXiv:2612.08962v1`, §5, p. 20) — proving nonexistence for all finite simple connected (or nonempty) well-ve-covered graphs with $\delta(G) \ge 3$ and $g(G) \ge 7$, without relying on Theorem 3.9 or Conjecture 5.5.
- **High-Risk Attack Points Verified by Both Referees:**
  - Part I §2 simultaneous blocker deletion (6-cycle exclusion of shared neighbors across $B \cup \{v\}$, preservation of inclusion-minimality).
  - Part I §4 unified elimination of $|E(v)| = 3$: Subcase B (uniqueness of hole $z \in N(a) \cap Z$ from §3 in $D'$) and Subcase C (strict distinctness of all 14 vertices, all 6 non-edges via 3-paths, and all 11 multi-center shared-neighbor cases in $\{v, e, g, d\} \to \{z, s, r, y\}$).
  - Part I §5 global $(|A|, |E|)$ minimization (valid handling of $|E(b)| = |A(b)| = k \ge 4$).
  - Part I §6 simultaneous paired switching (5-cycle exclusion preventing unmoved inactive centers from touching newly uncovered $q_e$; exact $+1$ parity shift in center-private neighbors of $z$).
  - Part II three-arm compatibility, cubic saturation, coincidence exclusion ($h_{ij} \ne e_k$), Universal Local Rule ($L \ne b$), and five-block instantiation on $(d, k, e)$ for $L = a$.

## 2. Computational & Adversarial Verification
- **`verify.py` (Python 3 stdlib only):** Audited line-by-line before execution; isolated execution exits with code `0` (0.77 s), verifying $C_7$, $C_9$, the 24-vertex cubic girth-7 McGee graph (`{5: 32, 6: 528, 7: 304, 8: 26}`), and $4428$ pair-compatibility assignments.
- **Dual Independent Adversarial Suites:**
  - Verified concrete girth-7/8 controls ($C_5$–$C_{11}$, $C_7$ with pendant $P_2$'s, $GP(13,5)$, Coxeter graph — directly exhibiting Part II's Case $L = a$ and size-8 minimal solutions — and Tutte–Coxeter graph).
  - Stress-tested Part I §2, §3, §4 (both active and inactive $r$), and §6 exchanges across 100 randomized girth-7 graphs each (100% pass).
  - Verified girth-7 realizability, unique inter-block edges, saturation, and exact $C_4$ obstructions for both the 4-block ($L = b$) and 5-block ($L = a$) templates of Part II.

## 3. LaTeX Build Verification & Non-Blocking Notes
- **`lualatex -interaction=nonstopmode paper.tex`:** Exit code `0`, clean 11-page PDF, zero missing glyphs.
- **Engine requirement:** Line 2 loads `\usepackage{fontspec}`, so `lualatex` or `xelatex` is required (not `pdflatex`).
- **Non-blocking cosmetic/exposition notes:** `\subsection` without `\section` numbers headings `0.1`–`0.11`. The reviewed proof is reproduced verbatim.

## 4. Literature Status (`2026-12-13`) & Adjacent References
- **Verdict:** `NO_PRIOR_SOLUTION_FOUND` across arXiv, Zenodo, DataCite, OpenAlex, zbMATH Open, OSF Preprints, Crossref, and Google Search as of `2026-12-13`.
- **No-Priority Disclaimer:** Public search through `2026-12-13` found no prior resolution of Conjecture 5.6; this audit makes no claim of priority.
