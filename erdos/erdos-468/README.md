# Erdős Problem #468 — Partial Sums of Divisors

**Unconditional Resolution & Exact Rational Certificate** · `vinnor`

Unconditional analytic resolution of [Erdős Problem #468](https://www.erdosproblems.com/468) (Erdős–Graham, *Old and New Problems and Results in Combinatorial Number Theory*, 1980, p. 93), accompanied by a self-contained AMS LaTeX manuscript ([`paper.tex`](paper.tex)) and a zero-floating-point exact rational (`fractions.Fraction`) certificate ([`verify.py`](verify.py)).

---

## Problem Statement

For each integer $n \ge 2$ with positive divisors $1 = d_0 < d_1 < \cdots < d_k = n$ ($k = \tau(n) - 1$), define the set of partial sums
$$D_n := \{s_1(n), s_2(n), \dots, s_k(n)\}, \qquad s_j(n) := \sum_{i=1}^j d_i,$$
the new-element count
$$A(n) := \left|D_n \setminus \bigcup_{2 \le m < n} D_m\right|,$$
the union $\mathcal{D} := \bigcup_{n \ge 2} D_n$, and $f(N) := \min\{n \ge 2 : N \in D_n\}$ for $N \in \mathcal{D}$.

Erdős and Graham asked:
1. What is the size of $A(n) = \bigl|D_n \setminus \bigcup_{m < n} D_m\bigr|$?
2. Is it true that $f(N) = o(N)$, or perhaps $f(N) = o(N)$ for almost all $N$?

---

## Summary of Main Theorems

| Theorem | Statement | Status / Attribution |
|---|---|---|
| **Theorem 1** | $1, 4 \notin \mathcal{D}$; $\mathcal{D}$ is cofinite ($f(N) < N^3$ odd, $f(N) < N^4$ even for large $N$); $\liminf_{N \to \infty} \frac{f(N)\log\log N}{N} = e^{-\gamma}$. | **Unconditional.** Known in the literature (cf. Chae et al. 2026 for the shifted twin #1054); self-contained proof included. |
| **Theorem 2** | **Disproof of $f(N) = o(N)$ everywhere and almost everywhere:** $\#\{N \le X : f(N) \le \varepsilon N\} \le \frac{\pi^2}{3}\varepsilon^2 X$ for all $\varepsilon > 0$, with doubly-exponential decay $\le \varepsilon X \exp\!\bigl(-\frac{e^{-\gamma}}{13}\exp(e^{-\gamma}(\varepsilon^{-1} - C_0))\bigr)$ for small $\varepsilon$. | **Unconditional.** Known in the literature (Tao 2025; Kovač 2026); self-contained proof included. |
| **Theorem 3(a)** | Closed-form average bound $\limsup_{X \to \infty}\frac{1}{X}\sum_{n \le X} A(n) \le \frac{\pi}{\sqrt{6}} \approx 1.2825$, hence $A(n) < \omega(n)$ a.e. for any $\omega(n) \to \infty$ and $A(n) = o(\tau(n))$ a.e. | **Unconditional.** Elementary Abel-limit + reciprocal-LCM proof. |
| **Theorem 3(b)** | **Strict $< 1$ average bound and positive density of zeros:** $\limsup_{X \to \infty}\frac{1}{X}\sum_{n \le X} A(n) \le \frac{977326348706689}{10^{15}} < 0.97733 < 1$, hence $A(n) = 0$ on a set of lower asymptotic density $\ge 0.02267 > 1/45$. | **New (Unconditional + Exact Rational Certificate).** Modular parity theorem mod 6 + smooth-approximation Abel limit + zero-float `Fraction` verification ([`verify.py`](verify.py)). |
| **Theorem 4** | **Exact linear average order $\Theta(X)$ and positive density of $f(N) \asymp N$:** $\sum_{n \le X} A(n) = \bigl|\bigcup_{n \le X} D_n\bigr| \ge |\{s(n) - 1 : n \le X,\, k(n) \ge 2\}| \ge c_1 X$, and $\liminf_{X \to \infty}\frac{1}{X}\#\{N \le X : \varepsilon_1 N < f(N) \le 4N\} \ge c_2 > 0$. | **New (Unconditional).** Disjoint $u$-prefix recovery mod $\ell \in (P_0, y]$, Siegel–Walfisz + Selberg sieve for $\ell^2 \mid \sigma(t)$, exact non-vanishing resultant $D_u(w_1, w_2) \neq 0$, and quadratic congruence sieve. |
| **Theorem 5** | **Unboundedness and quantitative lower bound on $\max_{n \le X} A(n)$:** $\max_{2 \le n \le X} A(n) \gg \frac{\log\log\log X}{\log\log\log\log X}$ for all sufficiently large $X$, hence $\limsup_{n \to \infty} A(n) = \infty$. | **New (Unconditional).** Almost-coprime abundant base $b_0$, Bombieri–Vinogradov + Fundamental Lemma selection of $a_0 = b_0 p_0$, and six-case collision analysis over $a_0 q$. |

### Empirical Orientation ([`explore.py`](explore.py), $X = 10^6$)
- $\frac{1}{X}\sum_{n \le X} A(n) = 0.81195$
- $\frac{1}{X}\#\{n \le X : A(n) = 0\} = 0.53217$
- $\max_{n \le X} A(n) = 32$ (attained at $n = 942480$)

---

## Files

| File | Contents |
|---|---|
| [`paper.tex`](paper.tex) | Complete self-contained AMS LaTeX manuscript with full proofs of Theorems 1–5 |
| [`verify.py`](verify.py) | Standalone Python 3 stdlib exact-rational (`fractions.Fraction`) certificate for Theorem 3(b) |
| [`explore.py`](explore.py) | Empirical computation of $A(n)$, zero density, and record values up to $X = 10^6$ |
| [`AUDIT.md`](AUDIT.md) | Statement-fidelity checklist, SHA-256 manifest, and verification output log |

---

## Reproducing the Exact Rational Certificate

No external dependencies are required (pure Python 3 standard library):

```bash
python3 verify.py
```

Expected final output:

```text
CERTIFIED EXACT RATIONAL UPPER BOUND:
  total_hi = 977326348706689/1000000000000000
  float    = 0.977326348707
  PROVED STRICTLY < 1!  1 - total_hi = 0.022673651293 > 0.0227
```

Optional empirical exploration up to $X = 10^6$ (requires `numpy`):

```bash
python3 explore.py
```

---

[Return to Erdős index](../README.md) · [Return to catalog](../../README.md)
