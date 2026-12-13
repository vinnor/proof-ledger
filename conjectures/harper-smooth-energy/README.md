# Power Saving for the Additive Energy of Polylogarithmically Smooth Integers (`arXiv:2612.05935v1`, §1.3)

**Unconditional Analytic Resolution & Exact Arithmetic Verification** · `vinnor`

Confirms the fixed-$K$ power-saving expectation stated by Adam J. Harper, Lilian Matthiesen, and Igor E. Shparlinski in [*Bounding the Additive Energy of Smooth Numbers*](https://arxiv.org/abs/2612.05935v1) (§1.3, p. 3, immediately following Theorem 1.1): for every fixed $K > 1$ and $y = (\log x)^K$, there exists $\sigma_K > 0$ such that
$$E_+\bigl(S(x,y)\bigr) \ll_K \Psi(x,y)^3 x^{-\sigma_K}.$$

---

## Problem Statement

For $x \ge 2$ and $y \ge 2$, let $S(x,y) := \{1 \le m \le x : P^+(m) \le y\}$ (including $1$), $\Psi(x,y) := |S(x,y)|$, and
$$E_+(S) := \#\bigl\{(a,b,c,d) \in S^4 : a + b = c + d\bigr\}.$$
In [arXiv:2612.05935v1](https://arxiv.org/abs/2612.05935v1), Theorem 1.1 establishes a saving of $\exp(-\delta \log x / \log\log x)$ over $\Psi(x,y)^3$ in the intermediate range, while prior power savings (Majeed–Shparlinski, [arXiv:2506.22192](https://arxiv.org/abs/2506.22192), Corollary 1.4) covered $K > 12$. Section 1.3 (p. 3) states the expectation that a power of $x$ is saved for every fixed $K > 1$.

---

## Summary of Main Results

| Result | Statement | Scope / Notes |
|---|---|---|
| **Theorem 1** (Compression Lemma) | Under a uniform hereditary divisor bound $|\mathcal{D} \cap [1, T]| \le N^{o(1)} T^\rho$ ($\rho \in (0,1)$, prime factors $\le N^{o(1)}$), no subset $B \subset A$ can satisfy both $|B| = N^{\rho + o(1)}$ and $|B - B| \le N^{\rho + o(1)}$. | **New (Unconditional).** Radical pruning + squarefree heavy divisor $q$ + unit-group reduction mod $Q = q/g$ + non-concentration on all divisors $d \mid Q$ + Bourgain–Gamburd–Sarnak (Invent. Math. 2010, Theorem 1.3). |
| **Theorem 2** (Main Result) | For every fixed $K > 1$, there exists $\sigma_K > 0$ such that for $y = (\log x)^K$ (and whenever $\log y / \log\log x \to K$), $E_+(S(x,y)) \ll_K \Psi(x,y)^3 x^{-\sigma_K}$. | Resolves the entire polylogarithmic range $K > 1$ (including $1 < K \le 12$). Does not claim the conjectural optimal bound $\Psi^2 + \Psi^4/x$ or uniformity as $K \downarrow 1$. |

---

## Files

| File | Contents |
|---|---|
| [`paper.tex`](paper.tex) | Complete self-contained AMS LaTeX proof of Lemmas 1–2 and Theorems 1–2 |
| [`verify.py`](verify.py) | Standalone Python 3 stdlib exact-arithmetic verification of the BSG graph lemma (1,022 graphs), squarefree unit-reduction controls, and smooth-number divisor/cofactor checks on $S(400, 13)$ and $S(600, 17)$ |
| [`AUDIT.md`](AUDIT.md) | Independent audit summary, prior-art screen, and verification output log |

---

## Reproducing the Exact Finite Checks

No external dependencies are required (pure Python 3 standard library):

```bash
python3 verify.py
```

Expected output:

```text
[PASS] Lemma 1 exact checks: 1,022 additive & multiplicative graphs + squarefree controls
[PASS] Smooth S(400,13): |A|=148, E_+=828108, q=30, 230 divisor/unit checks
[PASS] Smooth S(600,17): |A|=215, E_+=2466447, q=30, 358 divisor/unit checks
ALL SMOOTH ADDITIVE ENERGY EXACT CHECKS PASSED.
```

---

[Return to conjectures index](../README.md) · [Return to catalog](../../README.md)
