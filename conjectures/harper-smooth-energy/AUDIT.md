# Audit & Verification Log — Smooth Additive Energy Power Saving

## 1. Statement-Fidelity Checklist

- **Source:** Adam J. Harper, Lilian Matthiesen, and Igor E. Shparlinski, *Bounding the Additive Energy of Smooth Numbers*, [arXiv:2612.05935v1](https://arxiv.org/abs/2612.05935v1) (submitted 3 Dec 2026), §1.3, p. 3, final sentence after Theorem 1.1.
- **Exact scope:** For every fixed $K > 1$ and $y = (\log x)^K$ (or $\log y / \log\log x \to K$), there exists $\sigma_K > 0$ such that $E_+(S(x,y)) \ll_K \Psi(x,y)^3 x^{-\sigma_K}$, where $S(x,y)$ consists of all positive $y$-smooth integers $\le x$ (including $1$).
- **Explicit non-claims:** Does not establish the conjectural optimal order $\Psi^2 + \Psi^4/x$, an explicit exponent $\sigma_K$, or uniformity as $K \downarrow 1$.
- **External theorem dependency:** Bourgain–Gamburd–Sarnak, *Affine linear sieve, expanders, and sum-product*, Invent. Math. 179 (2010), Theorem 1.3 (p. 565, proof §5), used verbatim for squarefree moduli $Q$ with $1 > \delta_2 \ge \delta_1 > 0$, $|W| < Q^{1-\delta_1}$, and $|\pi_d(W)| > d^{\delta_2}$ for all $d \mid Q$ with $d > Q^{\delta_1/3}$.

## 2. Independent Mathematical Review

Two independent blind line-by-line reviews verified all steps of `paper.tex` from first principles with zero unresolved objections:

1. **BSG Graph Lemma & Plünnecke Inequality (Lemmas 1–2):** Exact padding, Markov bad-pair budget, pruning to $|U_1| \ge \frac{3}{4}|D| \ge \frac{\gamma}{4}M$, walk count $\frac{3}{2^{21}}\gamma^7 M^3 > 2^{-20}\gamma^7 M^3$, unique walk reconstruction from alternating labels in both additive and multiplicative abelian groups, and Petridis minimal-growth induction for $|jB| \le D^j |B|$.
2. **Hereditary Divisor Compression (Theorem 1):** Uniform exponent-tuple bound $\binom{\lfloor C\log N\rfloor}{s} = N^{o(1)}$ via $s! \le N^{1+o(1)}$, large-radical pruning, ascending prime crossing of $P = \sqrt{N}$, pigeonhole squarefree heavy divisor $q$, disjoint-translate bound $|C + C| \le |3B|/|B_0|$ using the original $B_0$, gcd-class reduction to $Q = q/g$ ($g = N^{o(1)}$) preserving $\gcd(b, Q) = 1$ via squarefreeness of $q$, and multiplicative BSG yielding $W = v_0 U_1 \subset C$ with $|W + W| + |W \cdot W| \le Q^{\rho + o(1)}$.
3. **Non-Concentration on All Divisors $d \mid Q$ & BGS Application:** Prime crossing of $d$ (including $u < d$ via $h = u$), cofactor inversion modulo $d$ via $\gcd(u/h, d) = 1$, uniform fiber bound $Q^{o(1)}(Q/d)^\rho$, and exact verification of all hypotheses of Bourgain–Gamburd–Sarnak Theorem 1.3 with $\delta_1 = \min(\rho, 1-\rho)/4$ and $\delta_2 = \rho/2$.
4. **Smooth-Number Verification (Theorem 2):** Rankin's trick with $\alpha = 1 - \log\log x / \log y = \rho + o(1)$, PNT distinct-prime lower bound $\Psi(x,y) = x^{\rho + o(1)}$, and diagonal contradiction yielding fixed $\sigma_K > 0$.

## 3. Prior-Art & Literature Screen (2026-12-13)

- **Closest prior results:** Harper–Matthiesen–Shparlinski (`arXiv:2612.05935v1`, Theorem 1.1) saves $\exp(-\delta \log x / \log\log x)$; Majeed–Shparlinski (`arXiv:2506.22192`, Corollary 1.4) gives a power saving for $K > 12$. The range $1 < K \le 12$ had no prior power-saving bound.
- **Public resolution repositories:** Checked `openai/math` (`0a7d702`, 14,007 preprint entries + Lean tree) and `1337isnot1337/solved-conjectures` (`c091f77`) — zero matching results.
- **Bibliographic & web search:** Checked arXiv, DataCite, Semantic Scholar, OpenCitations, Crossref, Hexagon, and Palomar — zero prior fixed-$K$ power-saving proofs located.

## 4. Exact Finite Verification Output

Command: `python3 -B verify.py`

```text
[PASS] Lemma 1 exact checks: 1,022 additive & multiplicative graphs + squarefree controls
[PASS] Smooth S(400,13): |A|=148, E_+=828108, q=30, 230 divisor/unit checks
[PASS] Smooth S(600,17): |A|=215, E_+=2466447, q=30, 358 divisor/unit checks
ALL SMOOTH ADDITIVE ENERGY EXACT CHECKS PASSED.
```
