# Linear Flatness for Zonotopes (`arXiv:2609.06259v3`, §5)

**Unconditional Analytic Resolution & Exact Rational Certificate** · `vinnor`

Resolves the asymptotic order question for the zonotope flatness constant posed by Matthias Beck and Samuel Everett in [*Lonely Runner Relations*](https://arxiv.org/abs/2609.06259v3) (§5, *Open Problems*), proving that every hollow full-dimensional $d$-dimensional zonotope has full lattice width at most $\sqrt{3(1+e)/4}\,d < 1.671\,d$, and therefore $\mathrm{flt}_{\mathrm{zon}}(d) = \Theta(d)$.

---

## Problem Statement

Let $\Lambda \subset \mathbb{R}^d$ be a full-rank lattice and $Z = \sum_{i=1}^m [-z_i, z_i] \subset \mathbb{R}^d$ a full-dimensional zonotope. The *full lattice width* of $Z$ with respect to $\Lambda$ is
$$w(Z, \Lambda) := \min_{v \in \Lambda^* \setminus \{0\}} \bigl(h_Z(v) + h_Z(-v)\bigr),$$
and the zonotope flatness constant is $\mathrm{flt}_{\mathrm{zon}}(d) := \sup \{w(Z,\Lambda) : \operatorname{int}(Z) \cap \Lambda = \emptyset\}$.

In [arXiv:2609.06259v3](https://arxiv.org/abs/2609.06259v3) (§5), Beck and Everett proved a linear lower bound (Corollary 8) and noted Banaszczyk's $O(d \log d)$ upper bound (recently improved to $O(d\sqrt{\log d})$ for general symmetric bodies by Letwin–Reis–Rothvoss, [arXiv:2610.29238](https://arxiv.org/abs/2610.29238)), asking for the true asymptotic value.

---

## Summary of Main Results

| Result | Statement | Scope / Notes |
|---|---|---|
| **Theorem 1** | Every hollow full-dimensional zonotope $Z \subset \mathbb{R}^d$ satisfies $w(Z,\Lambda) \le \sqrt{\frac{3(1+e)}{4}}\,d < 1.671\,d$. Equivalently, if $w(Z,\Lambda) > \sqrt{3(1+e)/4}\,d$, every translate of $Z$ meets $\Lambda$ in its interior. | **New (Unconditional).** Lewis position + smooth pushforward $\phi(s) = \frac{2}{\pi}\arctan(\sinh(s/\sqrt{2}))$ + orthogonal-projection matrix compression + Gaussian divergence + flat-torus Poincaré inequality. |
| **Theorem 2** | $\frac{1}{20}\,d < \mathrm{flt}_{\mathrm{zon}}(d) \le \sqrt{\frac{3(1+e)}{4}}\,d$ for all sufficiently large $d$, hence $\mathrm{flt}_{\mathrm{zon}}(d) = \Theta(d)$. | Settles the exact asymptotic order $\Theta(d)$. Determining the sharp leading constant in $[1/20, \sqrt{3(1+e)/4}]$ remains open. |
| **Corollary 3** | For a full-dimensional lattice zonotope $Z = \sum_{i=1}^m [0,z_i]$ ($z_i \in \Lambda$) where every origin hyperplane omits $\ge s$ generators, $\mu_\Lambda(Z) \le \min(1, Cd/s)$ with $C = \sqrt{3(1+e)/4}$. | Removes the $\log d$ factor from Henze–Malikiosis ([arXiv:1609.01939](https://arxiv.org/abs/1609.01939), Theorem 1.5 & Lemma 4.2). |

---

## Files

| File | Contents |
|---|---|
| [`paper.tex`](paper.tex) | Complete self-contained AMS LaTeX proof of Theorems 1–2 and Corollary 3 |
| [`verify.py`](verify.py) | Standalone Python 3 stdlib exact-rational (`fractions.Fraction`) verification of the matrix compression, trace, Jensen, constant enclosure, and lower-bound inequalities in dimensions $d = 2, 3, 4$ |
| [`AUDIT.md`](AUDIT.md) | Independent audit summary, prior-art check, SHA-256 manifest, and verification log |

---

## Reproducing the Exact Rational Checks

No external dependencies are required (pure Python 3 standard library):

```bash
python3 verify.py
```

Expected output:

```text
[PASS] 2D exact checks: 625 tanh + 81 sharper + positive/negative controls
[PASS] 3D and 4D exact asymmetric/anisotropic Lewis-frame checks passed
[PASS] Exact constant enclosure sqrt(3(1+e)/4) < 1.671 and Theorem 2 inequalities verified
ALL ZONOTOPE FLATNESS EXACT RATIONAL CHECKS PASSED.
```

---

[Return to conjectures index](../README.md) · [Return to catalog](../../README.md)
