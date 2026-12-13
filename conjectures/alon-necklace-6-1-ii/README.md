# Fair Splitting of Necklaces with Valued Beads — Question 6.1(ii) (`arXiv:2612.09956v1`, §6.2)

**Unconditional Combinatorial Resolution & Exact Rational Certificate** · `vinnor`

Answers the second part of Question 6.1 in Noga Alon, Anna Grabarz, Jarosław Grytczuk, and Magdalena Więcławska, [*Fair splitting of necklaces with valued beads*](https://arxiv.org/abs/2612.09956v1) (§6.2, p. 24), proving that for every $t \ge 1$ and $k$ colours, a whole-bead fair splitting using at most $(t-1)(k+1)$ cuts always exists with pairwise value discrepancy at most $(t-1)D \le (t-1)M$ (giving $c_t = t - 1$, independent of $k$ and necklace length $n$).

---

## Problem Statement

Let $x_1, \dots, x_n$ be an open necklace with bead colours $a_i \in [k]$ (each colour occurring $t q_a$ times with $q_a \in \mathbb{Z}_{\ge 0}$) and common additive values $v_i \ge 0$. Set
$$D := \max_{i,j:\, a_i = a_j} |v_i - v_j|, \qquad M := \max_i v_i.$$
Question 6.1(ii) of [arXiv:2612.09956v1](https://arxiv.org/abs/2612.09956v1) asks whether there exists a constant $c_t$ (depending only on $t$, independent of $k$ and $n$) such that a fair splitting into $t$ shares using at most $(t-1)(k+1)$ cuts achieves pairwise value discrepancy at most $c_t M$.

---

## Main Result

**Theorem 1 (Supported Cycle Rounding).** There exists a partition $(B_1, \dots, B_t)$ of $[n]$ into whole-bead shares such that:
1. every thief $p \in [t]$ receives exactly $q_a$ beads of each colour $a \in [k]$;
2. the number of cuts between consecutive beads is at most $(t-1)(k+1)$; and
3. every thief's total value $v(B_p) = \sum_{i \in B_p} v_i$ satisfies
$$\left|v(B_p) - \frac{1}{t}\sum_{i=1}^n v_i\right| \le \frac{t-1}{2}\,D,$$
so $|v(B_p) - v(B_{p'})| \le (t-1)D \le (t-1)M$ (hence $c_t = t - 1$).

**Scope note:** Resolves Question 6.1(ii) only. Makes no claim of EF1, does not address Question 6.1(i) or Conjecture 1.2, and does not assert optimality of $c_t = t - 1$.

---

## Files

| File | Contents |
|---|---|
| [`paper.tex`](paper.tex) | Complete self-contained AMS LaTeX proof of Theorem 1 |
| [`verify.py`](verify.py) | Standalone Python 3 stdlib exact-rational (`fractions.Fraction`) verification of the 4 $t=3$ controls + full algorithmic execution of Cost-Free Support Reduction and Monochromatic Cycle Rounding for $t = 3, 4$ and composite $t = 6$ |
| [`AUDIT.md`](AUDIT.md) | Independent audit summary, prior-art screen, and verification output log |

---

## Reproducing the Exact Rational Checks

No external dependencies are required (pure Python 3 standard library):

```bash
python3 verify.py
```

Expected output:

```text
[PASS] All 4 exact t=3 enumeration & negative controls verified
[PASS] Exact algorithmic rounding checks passed (steps: t=3 -> 0, t=4 -> 3, composite t=6 -> 5)
ALL ALON Q6.1(ii) EXACT RATIONAL CHECKS PASSED.
```

---

[Return to conjectures index](../README.md) · [Return to catalog](../../README.md)
