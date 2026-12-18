# Scope, prior art and audit

## Exact statement

[Xiaodong Niu, Jianguo Lei and Zihong Tian, *New results on nested
orthogonal arrays*, arXiv:2612.25934v1](https://arxiv.org/abs/2612.25934v1),
[§2.1, Conjecture 2.9](https://arxiv.org/html/2612.25934v1#S2.SS1),
ask for a $\mathrm{D}_3((2r+1)^2,4,2r+1)$ containing a
$\mathrm{D}_3(r^2,4,r)$ for each integer $r\ge2$. The array uses cyclic
alphabets; in each three-column projection the ordered differences
represent every diagonal coset once. The smaller scheme consists
of actual outer rows, on the same integer labels $0,\ldots,r-1$,
before development. Its difference conditions are tested modulo $r$,
the outer conditions modulo $s=2r+1$; the labels themselves do not change.

The stronger pairwise construction for $s\ge r\ge2$ is ancillary;
equality $s=r$ means the whole array. No single outer array containing
a whole tower, subgroup or homomorphism between the two groups,
post-development nested orthogonal array, or separate binary
construction after development is asserted. The subgroup hypothesis
of the source's Theorem 2.12 is not satisfied merely by sharing labels.

## Prior work and new construction

All numbered items are in Niu–Lei–Tian v1, §2.1.

- Theorem 2.6(1) gives the four-column affine array $(0,a,b,a+b)$ over
  any finite abelian group and its four bijective difference-pair maps.
  The proof uses its cyclic specialization with a common constant in
  the fourth column; the affine base and the original maps are not new.
- Corollary 2.7 already gives divisible orders $r\mid s$ by restricting
  to subgroup labels. Examples 1 and 2 give the pairs $(2,5)$, $(2,7)$ and
  $(3,7)$ by the Latin-square method. Theorem 2.8 and Corollary 2.10
  propagate the examples to $(2m,5m)$, $(2m,7m)$ and $(3m,7m)$.
  In particular, the first and third examples settle $r=2,3$ on the
  conjectured line, and nondivisible nesting is not new by itself.
- The contribution is a choice of short integer lifts simultaneously
  valid for the required rows. Subtracting the minimum of each marked
  row realizes the literal common labels, while each of the four
  tests in the outer scheme is unchanged by the row's translation.

## Independent research audit and exact controls

An independent mathematical audit checked the source definition, the
four inverse maps, the diameter bound for the lifted rows, and the
injection of the selected row indices even at equal and composite orders.
It compared an independently constructed array with the research
generator on 165 order pairs using counts of all ordered triples after
developing each projection. That counting method tests the coset
condition; it does not prove nesting of the developed arrays. It also
rejected twelve mutations, including the missing parity correction,
a duplicate or damaged outer row, and a shift of an inner row that
preserves its own difference condition but breaks literal containment.
The proof and finite controls originate in the Proof Ledger research
effort.

The standalone Python 3 checker tests 545 order pairs with literal row
containment and all four difference-pair tests of both arrays. With
$m^2$ rows and $m^2$ possible difference pairs, a full set of pairs
also certifies multiplicity one. Use `python3 -B verify.py`; the
checker rejects optimized Python because it uses assertions. The
general result is established by the written proof, not the finite
checks. No Lean verification is claimed.
