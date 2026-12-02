# Erdős Problem #18 — Practical Numbers & $h(n!)$

**Improved Bound** · Formalized & Verified (`v1.0.0`) · `vinnor`

Machine-verified proof of the upper bound
$$h(n!) = O\bigl((\log n)^3 \log\log(n + 16)\bigr)$$
for the minimum number $h(n!)$ of distinct divisors of $n!$ needed to represent every integer $1 \le m < n!$ as a subset sum (Erdős Problem #18 on practical numbers).

## Standalone Repository & Publication

The complete 13,586-line Lean 4.36.0 + Mathlib4 formalization, exact Python verification suite, LaTeX paper (`erdos18.tex`), and green CI pipeline are published in the dedicated standalone repository:

- **GitHub Repository (`v1.0.0`):** https://github.com/vinnor/erdos-18
- **Preprint:** Hexagon `2611.01177`
- **Formal Verification:** Lean 4.36.0 + Mathlib4 · 0 `sorry` · standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Main Formalized Theorems (in `vinnor/erdos-18`)

- `Erdos18.erdos18_alpha3_loglog` — $h(n!) = O((\log n)^3 \log\log(n + 16))$
- `Erdos18.erdos18_alpha3_loglog2` — $h(n!) = O((\log n)^3 (\log\log(n + 16))^2)$
- `Erdos18.erdos18_alpha4` — $h(n!) = O((\log n)^4)$
- `Erdos18.erdos18_alpha5` — $h(n!) = O((\log n)^5)$

[Return to Erdős index](../README.md) · [Return to catalog](../../README.md)
