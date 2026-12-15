# Verification and scope

The theorem uses [Meng–Zhang–Zhang, Definition 2.1 and Problem 5.1](https://arxiv.org/html/2612.16427v1): two positive orders, two simple undirected graphs, and a real internal weight at least zero. The cross blocks are all ones in both terms, and only the internal graphs are complemented. The result covers equal and unequal orders, singletons, zero weight, and every maximizing pair. The finite algebraic classification is polynomial in the orders, not a polynomial-time claim in binary input length.

## Prior-art scope and review status

- Meng–Zhang–Zhang give the balanced value and equality cases (Theorem 3.1), the zero-weight case (Definition 2.1), and the threshold reduction (Theorem 4.1). Their proper Kelmans move strictly improves the first spectral term at positive weight even for equal Perron coordinates: the old Rayleigh value agrees but the changed eigenvector equation rules out equality. Their Example 4.3 uses equitable quotients and an eigenvalue-sum resultant for the `(2,7)` comparison.
- [Zixuan He, Zenodo, 13 December 2026](https://doi.org/10.5281/zenodo.25146827), Theorem 1 gives the exact strict Perron edge rule and the log-ratio threshold construction at every positive weight. Theorem 2 classifies every phase and transition tie at `(2,b)` for `3 ≤ b ≤ 7` and for the swapped orders. Theorem 3 gives eventual optimizers for each `b ≥ 6` with a size-two part. Section 3 and Appendix A give the quotient and resultant comparisons.
- The [Omega `(2,7)` comment](https://github.com/the-omega-institute/trureturing/issues/43896#issuecomment-7667822231) gives the same strict edge test, equitable Kronecker-sum quotients, and an exact transition including ties. Two later comments report [small-weight structure for general orders](https://github.com/the-omega-institute/trureturing/issues/43896#issuecomment-7668509167) and [eventual optimizers with a size-two part](https://github.com/the-omega-institute/trureturing/issues/43896#issuecomment-7669053767).

The contribution assessed here is the bound of 19 interior and 23 total runs and the resulting all-order, all-weight, all-tie classification. The preceding overlap is not claimed as new.

## Exact finite checks and independent review boundary

The Python checker uses integer or rational arithmetic throughout. It verifies both signed cloning formulas in 128 rational Perron instances with a singleton opposite block, including eight instances in the small-mass regime. It also checks a separate explicit instance where the minus residual disagrees with a formula omitting its positive correction. The proof, not the finite checks, establishes the 23-run bound, the exact quotient-polynomial rule, and the phase and equality statements. These checks do not replace independent mathematical or prior-art review.

## Reproduction

Use Python 3.12 and pdfLaTeX from the package directory:

```sh
python3 -I -B -S verify.py
SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

There are no build outputs in the four-file package. No formal verification is claimed.
