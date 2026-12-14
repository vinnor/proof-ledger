# Erdős Problems

Written proofs, proposals and bound improvements, with verification status recorded for each problem.

| Folder | Problem | Result | Verification |
|---|---|---|---|
| [`erdos-18/`](erdos-18/README.md) | **Erdős #18** — Practical numbers & $h(n!)$ | $O((\log n)^3 \log\log(n+16))$ | Lean 4.36.0 + Mathlib4 (13,586 lines) · [vinnor/erdos-18](https://github.com/vinnor/erdos-18) |
| [`erdos-468/`](erdos-468/README.md) | **Erdős #468** — Partial sums of divisors | $\Theta(X)$ avg ($<0.97733$), $A(n)=0$ pos. density, $\max A(n) \gg \frac{\log_3 X}{\log_4 X}$ | Exact rational certificate ([`verify.py`](erdos-468/verify.py)) + AMS TeX ([`paper.tex`](erdos-468/paper.tex)) |
| [erdos-556/](erdos-556/README.md) | **Erdős #556** — Three-colour Ramsey numbers of cycles | $R_3(C_n) \le 4n-3$ for every $n \ge 4$ | [Lean 4.33.1](erdos-556/lean/Erdos556/Main.lean) · [Audit](erdos-556/AUDIT.md) · [PDF](erdos-556/erdos-556.pdf) · [TeX](erdos-556/erdos-556.tex) · [Original proposal](erdos-556/written-README.md) |

[Return to catalog](../README.md)
