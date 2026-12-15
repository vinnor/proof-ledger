# Open Conjectures

Proofs and counterexamples for published conjectures and open questions. The verification column describes the checks available for each result.

| Folder | Conjecture & Source | Result | Verification |
|---|---|---|---|
| [`semchankau-hypothesis-1/`](semchankau-hypothesis-1/README.md) | **Hypothesis 1** · Aliaksei Semchankau, midpoint compression after deletions · [arXiv:2010.04490v1, §2](https://arxiv.org/pdf/2010.04490v1#page=2) | **Disproved** (for arbitrarily large $N$, an $N$-point set forces diameter $\ge N^2/48$ under every injective midpoint-preserving integer relabeling after any deletion of at most $N/32$ points). | Written proof · exact Python checks of finite cases |
| [`tarhini-lobster-gap/`](tarhini-lobster-gap/README.md) | **Problem 1** · Tarhini & Gözüpek, packing colouring gap of lobsters · [arXiv:2605.16680v2](https://arxiv.org/abs/2605.16680v2) | **Disproved** (90 vertices, gap 4) | Written proof · exact Python checks of all central paths and single-vertex deletions |
| [`partition-parity-10-3/`](partition-parity-10-3/README.md) | **Conjecture 10.3** — Partitions with parts separated by parity · [arXiv:2611.38934v1](https://arxiv.org/abs/2611.38934v1) | **Proved** (both parts) | Lean 4.33.1 (5,288 lines, zero deps) · `verify.py` |
| [`partition-parity-10-1/`](partition-parity-10-1/README.md) | **Conjecture 10.1** — Non-unitary partitions with parts separated by parity · [arXiv:2611.38934v1](https://arxiv.org/abs/2611.38934v1) | **Proved** (both parts) | Lean 4.33.1 (4,085 lines, zero deps) · `verify.py` |
| [`line-graph-randic-3-5/`](line-graph-randic-3-5/README.md) | **Problem 3.5** — Line-graph Randić bound $R(L(F)) > |E(F)|/4$ · [arXiv:2612.04870v1](https://arxiv.org/abs/2612.04870v1) | **Disproved** ($F(400,998402,1200)$) | Lean 4.33.1 + Mathlib4 (642 lines) · `verify.py` |
| [`dow-recurrence-index-6-1/`](dow-recurrence-index-6-1/README.md) | **Conjecture 6.1** — Double occurrence words of index two · [arXiv:2612.00880v1](https://arxiv.org/abs/2612.00880v1) | **Proved** | Lean 4.33.1 + Mathlib4 (6,652 lines) · `verify.py` |
| [`cubic-isolation-critical-19/`](cubic-isolation-critical-19/README.md) | **Problem 19** — $K_{1,2}$-isolation vertex-criticality in triangle-free cubic graphs · [arXiv:2611.39474v1](https://arxiv.org/abs/2611.39474v1) | **Proved** | Lean 4.33.1 + Mathlib4 (21 modules, 81,831 lines, `leanchecker`) · `verify.py` |
| [`zonotope-flatness/`](zonotope-flatness/README.md) | **§5 Open Problem** — Asymptotic order of the zonotope flatness constant · [arXiv:2609.06259v3](https://arxiv.org/abs/2609.06259v3) | **Resolved** ($\Theta(d)$, $\le 1.671\,d$) | Analytic proof + exact `Fraction` `verify.py` |
| [`harper-smooth-energy/`](harper-smooth-energy/README.md) | **§1.3 Expectation** — Power saving for additive energy of smooth numbers ($\forall K>1$) · [arXiv:2612.05935v1](https://arxiv.org/abs/2612.05935v1) | **Proved** ($E_+(S) \ll_K \Psi^3 x^{-\sigma_K}$) | Analytic proof + exact finite `verify.py` |
| [`alon-necklace-6-1-ii/`](alon-necklace-6-1-ii/README.md) | **Question 6.1(ii)** — Fair splitting of necklaces with valued beads ($c_t = t-1$) · [arXiv:2612.09956v1](https://arxiv.org/abs/2612.09956v1) | **Proved** ($\le (t-1)D$, $\le (t-1)(k+1)$ cuts) | Combinatorial proof + exact `Fraction` `verify.py` |

| [well-ve-covered-girth-7/](well-ve-covered-girth-7/README.md) | **Well-ve-covered graphs — Conjecture 5.6** · [Büyükçolak & Kuenzel](https://arxiv.org/abs/2612.08962v1) | **Proved** for minimum degree at least three and girth at least seven | Combinatorial proof and finite graph checks |
| [gungor-wrsg-merger/](gungor-wrsg-merger/README.md) | **Weighted sampling by groups — §2** · [Güngör](https://doi.org/10.14744/sigma.2024.00134) | **Disproved** by two families of group mergers | Analytic counterexamples and exact rational checks |
| [deniz-square-gap/](deniz-square-gap/README.md) | **Well-covered squares — §5** · [Deniz](https://doi.org/10.31801/cfsuasmas.910947) | **Disproved** by an infinite family | Graph construction and subset enumeration |
| [gozupek-grundy-64/](gozupek-grundy-64/README.md) | **Grundy packing — Problem 6.4, final existence question** · [Gözüpek & Peterin](https://arxiv.org/abs/2409.00697v2) | **Yes** — non-diametrical exceptions exist | Graph construction and exact dynamic programming |

[Return to catalog](../README.md)
