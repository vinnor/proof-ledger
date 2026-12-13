# Audit & Verification Log — Alon et al. Question 6.1(ii)

## 1. Statement-Fidelity Checklist

- **Source:** Noga Alon, Anna Grabarz, Jarosław Grytczuk, and Magdalena Więcławska, *Fair splitting of necklaces with valued beads*, [arXiv:2612.09956v1](https://arxiv.org/abs/2612.09956v1) (submitted 6 Dec 2026), §6.2, Question 6.1 (second clause only, p. 24).
- **Exact scope:** For all integers $t \ge 1$, $k \ge 1$, colour multiplicities $t q_a$, and common additive bead values $v_i \ge 0$, there is a fair whole-bead splitting using at most $(t-1)(k+1)$ cuts with $|v(B_p) - V/t| \le \frac{t-1}{2} D$, hence pairwise discrepancy $\le (t-1)D \le (t-1)M$ ($c_t = t - 1$, independent of $k$ and $n$).
- **Explicit non-claims:** Does not claim EF1, does not resolve the first clause of Question 6.1 or Conjecture 1.2, and does not assert optimality of $c_t = t - 1$.
- **External theorem dependency:** Alon (1987), *Splitting necklaces*, Adv. Math. 63(3), Theorem 1.2 (p. 248), valid for all integers $t \ge 2$ (including composites).

## 2. Independent Mathematical Review

Two independent blind line-by-line reviews verified all steps of `paper.tex` from first principles with zero unresolved objections:

1. **Continuous splitting & edge cases:** Handles $n = 0$, $t = 1$, absent colours ($q_a = 0$), and $V = 0$ cleanly; rescaling piecewise-constant densities on $[0,n]$ yields $m \le k + 1$ continuous probability measures on $[0,1]$.
2. **Support reduction & dimension bound:** Minimizing $|\operatorname{supp}(y)|$ over feasible nonnegative arrays supported inside $\operatorname{supp}(f)$ forces injectivity of $L: H \to \mathbb{R}^t$ into the $(t-1)$-dimensional sum-zero hyperplane, giving $\dim H \le t - 1$.
3. **Monochromatic cycle rounding:** Simple cycles in the bead–slot bipartite graph are even and monochromatic; minimum cycle weight satisfies $\delta \le 1/2$; alternating $\pm \delta$ strictly lowers $\dim H$ (at most $t - 1$ steps); each affected thief appears at most once on a simple monochromatic cycle, incurring value change $\le \delta D \le D/2$.
4. **Forest integrality & cut count:** Leaf-peeling on the terminating forest yields whole-bead assignments meeting all colour quotas; interior sample points $s_1 < \dots < s_n$ inside original positive pieces inject every final owner change into a disjoint open interval $(s_i, s_{i+1})$ containing an original cut, preserving the $(t-1)(k+1)$ cut budget.

## 3. Prior-Art & Literature Screen (2026-12-13)

- **Direct source:** `arXiv:2612.09956v1` (6 Dec 2026) poses Question 6.1(ii) openly in §6.2; §2 treats $t = 2$ only.
- **Public resolution repositories:** Checked `openai/math` (`0a7d702`, 14,007 preprint entries + Lean tree) and `1337isnot1337/solved-conjectures` (`c091f77`) — zero matching results.
- **Bibliographic & web search:** Checked arXiv, DataCite, Semantic Scholar, OpenCitations, Hexagon, and Palomar — no competing resolution of Question 6.1(ii) located.

## 4. Exact Rational Verification Output

Command: `python3 -B verify.py`

```text
[PASS] All 4 exact t=3 enumeration & negative controls verified
[PASS] Exact algorithmic rounding checks passed (steps: t=3 -> 0, t=4 -> 3, composite t=6 -> 5)
ALL ALON Q6.1(ii) EXACT RATIONAL CHECKS PASSED.
```
