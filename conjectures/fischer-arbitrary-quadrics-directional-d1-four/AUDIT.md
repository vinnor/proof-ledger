# Scope, prior art and audit

## Exact statement and attribution

[Adithya Prabha and Yash Pattekar, *A sharp cut inequality and four-block
bounds for Marcus's block-permanent conjecture with $2\times2$ blocks*,
arXiv:2612.27459v1](https://arxiv.org/abs/2612.27459v1), §5 immediately
after Conjecture 5.1, ask whether the full
$\mathrm{D1}^{\mathrm{gen}}(4)$ inequality holds for three unrestricted
homogeneous complex quadrics when all three have rank at least three.
The Fischer product and the adjoint formula used here are from the
conventions in [§2.1, Lemma 2.1(a)](https://arxiv.org/html/2612.27459v1#S2.SS1).
[Proposition 5.3(b)](https://arxiv.org/html/2612.27459v1#S5) explains the
unused-coordinate specialization: the four-by-four permanent is twice
the three-by-three permanent, while multiplying the product of the
quadrics by the unused unit coordinate preserves its squared norm.

The construction uses a common sum of $r=131072$ squares scaled by $1/64$
and dimension $d=r+3=131075$. Each quadric has rank at least $r$ by
restriction to the common coordinates. Real rational coefficients are
admissible over the complex field. With the full expression in the source,
the norm term is $6611503619/4096$, the three-by-three permanent is
$1614226$, and the four-by-four permanent is $3228452$. Their signed
combination is exactly $-366077/4096$.

## Related statements and scope limits

- Prabha–Pattekar prove $\mathrm{D1}^{\mathrm{gen}}(2)$ and
  $\mathrm{D1}^{\mathrm{gen}}(3)$ (Proposition 5.3(a)). Their
  [Corollary 6.2](https://arxiv.org/html/2612.27459v1#S6) proves the
  four-block directional inequality when at least one input has rank at
  most two, in particular the product-restricted $\mathrm{D1}(4)$.
- Remark 5.5 shows failure of a different, dropped-term inequality for
  arbitrary quadrics: its example has positive full directional
  difference once the $T_2$ term is restored. In
  [Remark 6.5](https://arxiv.org/html/2612.27459v1#S6) the rank-three test
  quadric gives the contracted gap $\Phi_e=-1216$, but the full gap is
  $\mathrm{D1}_e=-1216+47360=46144>0$. Our witness gives a negative
  **full** difference, not a re-use of either calculation.
- No assertion is made about the classical Marcus block-permanent
  conjecture, five blocks, the low-rank case, or minimum rank or dimension.
  The rank here is the rank of an input quadratic form, not the rank of a
  Gram or block matrix.

## Independent research audit and exact reproduction

A separate mathematical audit of the research witness verified admissible
rank and unit direction, the cancellation of the linear tail term, and
the Laplacian recurrence. It computed the squared norm and both
permanents independently by factorial-weighted expansion in small tail
dimensions and exact interpolation: at most three tail labels can
contribute to a degree-six product term, and each Gram entry is affine in
tail dimension. The calculation included the fourth vector and checked
additional exact dimensions. Removing the common tail reverses the sign,
a control distinct from the frozen counterexample. The construction and
checker originate in the Proof Ledger research effort.

The standalone Python 3 checker computes the tail moments by partitioning
multidegrees, independently of the TeX Laplacian argument. It checks the
exact norm, three-by-three permanent and negative difference, and a
positive sign control at a different tail parameter. The proof gives
the exact conversion to the four-vector directional expression. Use
`python3 -B verify.py`; optimized Python is rejected because the checker
uses assertions. These are exact finite checks, not a Lean package.
