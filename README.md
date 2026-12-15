# proof-ledger

Mathematical proofs, counterexamples and bounds organized by problem class. Each entry lists its verification method, including Lean formalizations where available and executable checks for specific computations.

[![Verify Proofs](https://github.com/vinnor/proof-ledger/actions/workflows/verify.yml/badge.svg)](https://github.com/vinnor/proof-ledger/actions/workflows/verify.yml)

---

## Erdős Problems

| Problem | Status | Verification | Folder / Artifacts |
|---|---|---|---|
| [**Erdős #18** — Practical numbers & $h(n!) = O((\log n)^3 \log\log(n+16))$](erdos/erdos-18/README.md) | Improved Bound (13,586 lines) | Lean 4.36.0 + Mathlib4 · `propext`, `Classical.choice`, `Quot.sound` | [`erdos/erdos-18/`](erdos/erdos-18/README.md) · [vinnor/erdos-18 (`v1.0.0`)](https://github.com/vinnor/erdos-18) · Hexagon `2611.01177` |
| [**Erdős #468** — Partial sums of divisors ($A(n)$ & $f(N)$)](erdos/erdos-468/README.md) | Unconditional Resolution | Analytic Proofs + Zero-Float Exact `Fraction` Certificate (`< 0.97733 < 1`) | [`erdos/erdos-468/`](erdos/erdos-468/README.md) · [Python](erdos/erdos-468/verify.py) · [TeX](erdos/erdos-468/paper.tex) · [Audit](erdos/erdos-468/AUDIT.md) |
| [**Erdős #556** — Three-colour Ramsey numbers of cycles](erdos/erdos-556/README.md) | $R_3(C_n) \le 4n-3$ for every $n \ge 4$ | Lean 4.33.1 · Mathlib · `leanchecker` | [Lean](erdos/erdos-556/lean/Erdos556/Main.lean) · [PDF](erdos/erdos-556/erdos-556.pdf) · [TeX](erdos/erdos-556/erdos-556.tex) · [Original proposal](erdos/erdos-556/written-README.md) |

Browse all entries in [`erdos/`](erdos/README.md).

---

## Open Conjectures

| Conjecture & Source | Result | Verification | Folder / Artifacts |
|---|---|---|---|
| [**Upper paired domination in triangle-free graphs: Theorem 19 extension**](conjectures/alizadeh-upper-paired/README.md)<br>Hadi Alizadeh & Didem Gözüpek · [DMTCS p. 14](https://dmtcs.episciences.org/articles/7331/download#page=14) | **No** (connected triangle-free graphs of arbitrarily large minimum degree can satisfy $\Gamma_{\rm pr}=2\Gamma$ without being $K_2$ or $C_5$). | Written proof · exact Python checks of finite cases | [`conjectures/alizadeh-upper-paired/`](conjectures/alizadeh-upper-paired/README.md) · [Python](conjectures/alizadeh-upper-paired/verify.py) · [TeX](conjectures/alizadeh-upper-paired/paper.tex) · [Audit](conjectures/alizadeh-upper-paired/AUDIT.md) |
| [**Midpoint compression after deletions: Hypothesis 1**](conjectures/semchankau-hypothesis-1/README.md)<br>Aliaksei Semchankau · [arXiv:2010.04490v1, §2](https://arxiv.org/pdf/2010.04490v1#page=2) | **Disproved** (for arbitrarily large $N$, an $N$-point set forces diameter $\ge N^2/48$ under every injective midpoint-preserving integer relabeling after any deletion of at most $N/32$ points). | Written proof · exact Python checks of finite cases | [`conjectures/semchankau-hypothesis-1/`](conjectures/semchankau-hypothesis-1/README.md) · [Python](conjectures/semchankau-hypothesis-1/verify.py) · [TeX](conjectures/semchankau-hypothesis-1/paper.tex) · [Audit](conjectures/semchankau-hypothesis-1/AUDIT.md) |
| [**Packing colouring gap of lobsters: Problem 1**](conjectures/tarhini-lobster-gap/README.md)<br>Batoul Tarhini & Didem Gözüpek · [arXiv:2605.16680v2](https://arxiv.org/abs/2605.16680v2) | **Disproved** (90 vertices, gap 4) | Written proof · exact Python checks of all central paths and single-vertex deletions | [`conjectures/tarhini-lobster-gap/`](conjectures/tarhini-lobster-gap/README.md) · [Python](conjectures/tarhini-lobster-gap/verify.py) · [TeX](conjectures/tarhini-lobster-gap/paper.tex) · [Audit](conjectures/tarhini-lobster-gap/AUDIT.md) |
| [**Partitions with Parts Separated by Parity — Conjecture 10.3**](conjectures/partition-parity-10-3/README.md)<br>Alanazi, Kalita, Mahanta & Saikia · [arXiv:2611.38934v1](https://arxiv.org/abs/2611.38934v1) | **Proved** (both parts) | Lean 4.33.1 (zero dependencies, 5,288 lines) · `propext`, `Classical.choice`, `Quot.sound` | [`conjectures/partition-parity-10-3/`](conjectures/partition-parity-10-3/README.md) · [Spec](conjectures/partition-parity-10-3/Spec.lean) · [Proof](conjectures/partition-parity-10-3/Proof.lean) · [Python](conjectures/partition-parity-10-3/verify.py) · [TeX](conjectures/partition-parity-10-3/paper.tex) · [Audit](conjectures/partition-parity-10-3/AUDIT.md) |
| [**Partitions with Parts Separated by Parity — Conjecture 10.1**](conjectures/partition-parity-10-1/README.md)<br>Alanazi, Kalita, Mahanta & Saikia · [arXiv:2611.38934v1](https://arxiv.org/abs/2611.38934v1) | **Proved** (both parts) | Lean 4.33.1 (zero dependencies, 4,085 lines) · `propext`, `Classical.choice`, `Quot.sound` | [`conjectures/partition-parity-10-1/`](conjectures/partition-parity-10-1/README.md) · [Spec](conjectures/partition-parity-10-1/Spec.lean) · [Proof](conjectures/partition-parity-10-1/Proof.lean) · [Python](conjectures/partition-parity-10-1/verify.py) · [TeX](conjectures/partition-parity-10-1/paper.tex) · [Audit](conjectures/partition-parity-10-1/AUDIT.md) |
| [**Line-Graph Randić Lower Bound — Problem 3.5**](conjectures/line-graph-randic-3-5/README.md)<br>Aleksandar Ilić · [arXiv:2612.04870v1](https://arxiv.org/abs/2612.04870v1) | **Disproved** ($F(400, 998402, 1200)$) | Lean 4.33.1 + Mathlib4 (642 lines) · `propext`, `Classical.choice`, `Quot.sound` | [`conjectures/line-graph-randic-3-5/`](conjectures/line-graph-randic-3-5/README.md) · [Spec](conjectures/line-graph-randic-3-5/Spec.lean) · [Proof](conjectures/line-graph-randic-3-5/Proof.lean) · [Python](conjectures/line-graph-randic-3-5/verify.py) · [TeX](conjectures/line-graph-randic-3-5/paper.tex) · [Audit](conjectures/line-graph-randic-3-5/AUDIT.md) |
| [**Double Occurrence Words — Conjecture 6.1**](conjectures/dow-recurrence-index-6-1/README.md)<br>Cohen-Rider, Riehl & Wang Hu · [arXiv:2612.00880v1](https://arxiv.org/abs/2612.00880v1) | **Proved** (index two) | Lean 4.33.1 + Mathlib4 (6,652 lines) · `propext`, `Classical.choice`, `Quot.sound` | [Spec](conjectures/dow-recurrence-index-6-1/Spec.lean) · [Proof](conjectures/dow-recurrence-index-6-1/Proof.lean) · [Python](conjectures/dow-recurrence-index-6-1/verify.py) · [TeX](conjectures/dow-recurrence-index-6-1/paper.tex) · [Audit](conjectures/dow-recurrence-index-6-1/AUDIT.md) |
| [**$K_{1,2}$-Isolation in Triangle-Free Cubic Graphs — Problem 19**](conjectures/cubic-isolation-critical-19/README.md)<br>Büyükçolak & Yetgin · [arXiv:2611.39474v1](https://arxiv.org/abs/2611.39474v1) | **Proved** (vertex-criticality) | Lean 4.33.1 + Mathlib4 (21 modules, 81,831 lines, `leanchecker`) · `propext`, `Classical.choice`, `Quot.sound` | [`conjectures/cubic-isolation-critical-19/`](conjectures/cubic-isolation-critical-19/README.md) · [Spec](conjectures/cubic-isolation-critical-19/lean/Conjectures/Spec.lean) · [Main](conjectures/cubic-isolation-critical-19/lean/Conjectures/CubicIsolationCritical19.lean) · [Python](conjectures/cubic-isolation-critical-19/verify.py) · [TeX](conjectures/cubic-isolation-critical-19/paper.tex) · [Audit](conjectures/cubic-isolation-critical-19/AUDIT.md) |
| [**Linear Flatness for Zonotopes — §5 Open Problem**](conjectures/zonotope-flatness/README.md)<br>Beck & Everett · [arXiv:2609.06259v3](https://arxiv.org/abs/2609.06259v3) | **Resolved** ($\mathrm{flt}_{\mathrm{zon}}(d) = \Theta(d)$, $\le 1.671\,d$) | Analytic Proof + Zero-Float Exact `Fraction` Certificate ($d=2,3,4$) | [`conjectures/zonotope-flatness/`](conjectures/zonotope-flatness/README.md) · [Python](conjectures/zonotope-flatness/verify.py) · [TeX](conjectures/zonotope-flatness/paper.tex) · [Audit](conjectures/zonotope-flatness/AUDIT.md) |
| [**Additive Energy of Smooth Numbers — §1.3 Power Saving**](conjectures/harper-smooth-energy/README.md)<br>Harper, Matthiesen & Shparlinski · [arXiv:2612.05935v1](https://arxiv.org/abs/2612.05935v1) | **Proved** ($\forall K>1,\; E_+(S) \ll_K \Psi^3 x^{-\sigma_K}$) | Analytic Proof + Exact Finite Certificate (1,022 graphs, smooth divisor checks) | [`conjectures/harper-smooth-energy/`](conjectures/harper-smooth-energy/README.md) · [Python](conjectures/harper-smooth-energy/verify.py) · [TeX](conjectures/harper-smooth-energy/paper.tex) · [Audit](conjectures/harper-smooth-energy/AUDIT.md) |
| [**Fair Splitting of Necklaces with Valued Beads — Question 6.1(ii)**](conjectures/alon-necklace-6-1-ii/README.md)<br>Alon, Grabarz, Grytczuk & Więcławska · [arXiv:2612.09956v1](https://arxiv.org/abs/2612.09956v1) | **Proved** ($c_t = t-1$, $\le (t-1)(k+1)$ cuts) | Combinatorial Proof + Zero-Float Exact `Fraction` Rounding Certificate ($t=3,4,6$) | [`conjectures/alon-necklace-6-1-ii/`](conjectures/alon-necklace-6-1-ii/README.md) · [Python](conjectures/alon-necklace-6-1-ii/verify.py) · [TeX](conjectures/alon-necklace-6-1-ii/paper.tex) · [Audit](conjectures/alon-necklace-6-1-ii/AUDIT.md) |

| [**Well-ve-covered graphs — Conjecture 5.6**](conjectures/well-ve-covered-girth-7/README.md)<br>[Büyükçolak & Kuenzel](https://arxiv.org/abs/2612.08962v1) | **Proved** for minimum degree at least three and girth at least seven | Combinatorial proof and finite graph checks | [Python](conjectures/well-ve-covered-girth-7/verify.py) · [TeX](conjectures/well-ve-covered-girth-7/paper.tex) · [Audit](conjectures/well-ve-covered-girth-7/AUDIT.md) |
| [**Weighted sampling by groups — §2**](conjectures/gungor-wrsg-merger/README.md)<br>[Güngör](https://doi.org/10.14744/sigma.2024.00134) | **Disproved** by two families of group mergers | Analytic counterexamples and exact rational checks | [Python](conjectures/gungor-wrsg-merger/verify.py) · [TeX](conjectures/gungor-wrsg-merger/paper.tex) · [Audit](conjectures/gungor-wrsg-merger/AUDIT.md) |
| [**Well-covered squares — §5**](conjectures/deniz-square-gap/README.md)<br>[Deniz](https://doi.org/10.31801/cfsuasmas.910947) | **Disproved** by an infinite family | Graph construction and subset enumeration | [Python](conjectures/deniz-square-gap/verify.py) · [TeX](conjectures/deniz-square-gap/paper.tex) · [Audit](conjectures/deniz-square-gap/AUDIT.md) |
| [**Grundy packing — Problem 6.4, final existence question**](conjectures/gozupek-grundy-64/README.md)<br>[Gözüpek & Peterin](https://arxiv.org/abs/2409.00697v2) | **Yes** — non-diametrical exceptions exist | Graph construction and exact dynamic programming | [Python](conjectures/gozupek-grundy-64/verify.py) · [TeX](conjectures/gozupek-grundy-64/paper.tex) · [Audit](conjectures/gozupek-grundy-64/AUDIT.md) |

Browse all entries in [`conjectures/`](conjectures/README.md).

---

## Verification Standard

Items 1–3 apply to Lean packages. For entries with a written proof and Python checks, the manuscript establishes the general result and the script checks the specified examples or certificates.

Every entry deposited in this repository is checked automatically in CI (`.github/workflows/verify.yml`) against four invariants:

1. **Specification lock:** `Spec.lean` disables `autoImplicit`, encodes the original mathematical definitions and concrete boundary examples verbatim, and is preserved byte-for-byte at the top of `Proof.lean`.
2. **Kernel verification:** Lean compiles both `Spec.lean` and `Proof.lean` with `-DwarningAsError=true` and zero forbidden constructs (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `@[extern]`).
3. **Axiom discipline:** `#print axioms` for the main theorem is restricted strictly to the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
4. **Independent exact check:** A standalone exact-arithmetic Python script (`verify.py`) independently checks published examples, sharp boundary cases, and finite certificates.

## License

MIT — see [LICENSE](LICENSE).
