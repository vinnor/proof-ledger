# Erdős Problems

Machine-verified resolutions and bound improvements on open Erdős problems, one folder per problem.

| Folder | Problem | Result | Verification |
|---|---|---|---|
| [`erdos-18/`](erdos-18/README.md) | **Erdős #18** — Practical numbers & $h(n!)$ | $O((\log n)^3 \log\log(n+16))$ | Lean 4.36.0 + Mathlib4 (13,586 lines) · [vinnor/erdos-18](https://github.com/vinnor/erdos-18) |
| [`erdos-468/`](erdos-468/README.md) | **Erdős #468** — Partial sums of divisors | $\Theta(X)$ avg ($<0.97733$), $A(n)=0$ pos. density, $\max A(n) \gg \frac{\log_3 X}{\log_4 X}$ | Exact rational certificate ([`verify.py`](erdos-468/verify.py)) + AMS TeX ([`paper.tex`](erdos-468/paper.tex)) |

[Return to catalog](../README.md)
