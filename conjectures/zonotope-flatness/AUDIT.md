# Audit & Verification Log — Linear Flatness for Zonotopes

## 1. Statement-Fidelity Checklist

- **Source:** Matthias Beck and Samuel Everett, *Lonely Runner Relations*, [arXiv:2609.06259v3](https://arxiv.org/abs/2609.06259v3), §5 (*Open Problems*) and Corollary 8.
- **Exact question:** Given the linear lower bound (Corollary 8) and Banaszczyk's $O(d\log d)$ upper bound, determine the true asymptotic behavior of the flatness constant for $d$-dimensional zonotopes.
- **Resolution scope:** Theorem 1 establishes $w(Z,\Lambda) \le \sqrt{3(1+e)/4}\,d < 1.671\,d$ for every hollow full-dimensional zonotope $Z \subset \mathbb{R}^d$ and full-rank lattice $\Lambda \subset \mathbb{R}^d$. Combined with the repaired Beck–Everett lower bound $> d/20$ (Theorem 2), this determines the exact asymptotic order $\mathrm{flt}_{\mathrm{zon}}(d) = \Theta(d)$. The sharp leading constant in $[1/20, \sqrt{3(1+e)/4}]$ remains open.
- **Secondary consequence:** Corollary 3 substitutes $Cd$ for $O(d\log d)$ in Henze–Malikiosis ([arXiv:1609.01939](https://arxiv.org/abs/1609.01939), Theorem 1.5 and Lemma 4.2) for general-position lattice zonotopes.

## 2. Independent Mathematical Review

Two independent blind line-by-line reviews verified all steps of `paper.tex` from first principles with zero unresolved objections:

1. **Lewis position:** Coercivity on $\mathrm{SL}(d,\mathbb{R})$ for spanning nonzero generators, smoothness at the minimizer ($A_0 z_i \neq 0$), trace-zero symmetric variation yielding $\sum_i a_i u_i u_i^T = I_d$, and support bound $h_Z(v) \le \sqrt{d}\|v\|_2$.
2. **Pushforward & matrix compression:** Global injectivity and diffeomorphism property of $F(g) = \sum_i a_i \phi(u_i^T g) u_i$ for $\phi(s) = \frac{2}{\pi}\arctan(\sinh(\beta s))$ ($\beta = 1/\sqrt{2}$); orthogonal projection $P = C^T M C \preceq I_m$ yielding $\sum_k D_k M D_k \preceq \beta^2 J$; noncommuting trace inequality $\sum_k \|M D_k M\|_F^2 \le \tr(M^3 \sum_k D_k M D_k) \le \beta^2 \tr(M^2)$; and Jensen moment bound $\mathbb{E}[\tr(M^2)] \le \frac{\pi^2(1+e)}{4} d$.
3. **Gaussian divergence & torus Poincaré:** $W^{1,2}(\gamma_d)$ cutoff justification for $W_j = \delta(M e_j)$, validity of integration by parts on smooth $\Lambda$-periodic tests via compact support of $X$ in $Z$, exact bound $\mathbb{E}\|W\|_2^2 \le \frac{3\pi^2(1+e)}{8} d$, flat-torus Poincaré constant $(4\pi^2 \lambda_1(\Lambda^*)^2)^{-1}$, approximate-identity mollification on $Y = (r/2) X$, and interior covering via $r Z \subset \operatorname{int}(Z)$ for $r < 1$.
4. **Lower bound & covering radius:** Exact union-bound inequalities in Theorem 2 and centering/sublattice argument in Corollary 3.

## 3. Prior-Art & Literature Screen (2026-12-13)

- **Direct source:** `arXiv:2609.06259v3` (Beck–Everett, updated 2026-11-24) §5 states the open question directly; the 2026-11-30 MathAudit repair addresses only Corollary 8 and the special lonely-runner family.
- **Closest general bounds:** Banaszczyk (1996), $O(d\log d)$; Letwin–Reis–Rothvoss (`arXiv:2610.29238`, Oct 2026), $O(d\sqrt{\log d})$ for general symmetric convex bodies; Reis (`arXiv:2605.23866`, May 2026), optimal vector balancing for zonotopes (uses Lewis position, does not prove linear lattice flatness).
- **Public resolution repositories:** Checked `openai/math` (`0a7d702`, 14,007 preprint entries + full Lean tree) and `1337isnot1337/solved-conjectures` (`c091f77`) — zero matching results.
- **Targeted web & arXiv search:** No prior linear $O(d)$ lattice flatness bound for general zonotopes located.

## 4. Exact Rational Verification Output

Command: `python3 -B verify.py`

```text
[PASS] 2D exact checks: 625 tanh + 81 sharper + positive/negative controls
[PASS] 3D and 4D exact asymmetric/anisotropic Lewis-frame checks passed
[PASS] Exact constant enclosure sqrt(3(1+e)/4) < 1.671 and Theorem 2 inequalities verified
ALL ZONOTOPE FLATNESS EXACT RATIONAL CHECKS PASSED.
```

Additional independent high-dimensional numerical stress checks (450 Lewis frames in $d = 2, 3, 4, 5, 8$ including ill-conditioned frames, 60-point Gauss–Hermite quadrature verifying $\mathbb{E}[\phi'(G_1)^{-2}] = \pi^2(1+e)/4$ to $10^{-12}$, and direct Monte Carlo checks of $\mathbb{E}\|W\|_2^2$ on $d=3, 5$ cubes and asymmetric zonotopes) also passed cleanly.
