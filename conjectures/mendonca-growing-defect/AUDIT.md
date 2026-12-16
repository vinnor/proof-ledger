# Scope, prior work and verification

## Source and exact scope

The growing-defect question is in [Mendonça, §5, p. 13](https://arxiv.org/pdf/2612.25142v1#page=13), referring to Theorem 4 and (15). The counts are of operator assignments with unit leaves, modulo the full rooted tree automorphism group, not counts of assignments on an ordered tree or of distinct root values. The normalized defect is $j=(q^N-v)/(q-1)$ for root value $v$. The question asks for validity along every positive integral sequence with $j\log j=o(N)$, at each fixed integral arity $q\ge2$. Defect one, including subsequences of depths with $j=1$, is exact. The proof does not determine when (15) stops holding and does not answer the diagonal question (35).

## Prior work

Source comparison on 2026-12-16 UTC, using the [arXiv record](https://arxiv.org/abs/2612.25142v1) and the primary manuscript. Mendonça's Lemma 3 and Theorem 4 already establish the multiset recurrence once $q^N>j$, fixed-defect polynomiality and the arity-independent Euler leading coefficient. Proposition 6 gives a ranked-binary-skeleton interpretation of the leading term. The stable-arity identification in (26) credits the classical rooted-tree array for leaves at a common level (Huberman and Hogg; OEIS [A290353](https://oeis.org/A290353)); Proposition 8 gives high-coefficient stabilization. The alternating-permutation and increasing-tree connection is classical (see [Donaghey](https://doi.org/10.1016/0097-3165(75)90002-3)). Neither fixed-defect coefficient stabilization nor the neighboring [A290354](https://oeis.org/A290354) conjectured diagonal asymptotic discussed in §5 supplies this growing-defect comparison. The new estimate controls relative error using a harmonic shift, uniformly over defects and arities.

## Independent review of the underlying argument

A separate review of the source argument examined the following risks.

- **Group action and shallow boundary.** An unordered child multiset and the root operator determine the orbit. Repeated children do not justify dividing the plane count by a constant. Minimum roots retain all child classes, with defect $q^n$ plus their largest defect, so they already contribute at $j=q^n$. A single positive sum child contributes precisely the old count. At an even split, identical pairs add the missing half of the diagonal.
- **Euler normalization.** Position of the maximum determines the alternating orientation, even at an endpoint. The volume recurrence maps the positive sine comparison function to its scalar multiple and provides a central mass of at least $1/6$.
- **Sharp side of truncation.** Both child shifts in a central split improve by at least $C/3$. Convexity and the integrated derivative apply even when the lower comparison crosses zero. The zero power in the defect-one factor is one.
- **Uniform high arity and large defects.** On the upper side, designate one largest positive part. Every other part has defect at most half the total and pays a geometric factor. The resulting bound works even when the defect is much larger than the current depth. Binary slack covers all the extras, including the minimum-root bound where those roots are possible.
- **Limit along arbitrary sequences.** The relative correction is $O(j\log j/N)$. The lower and upper bounds squeeze the ratio without requiring $j$ to increase or diverge.

The review included independent orbit enumeration and exact stress cases near both transition scales. These checks are not formal certification.

## Exact finite checks

Run `python3 -B verify.py` with assertions enabled. All arithmetic is integral or rational.

- Exhaust 41,216 ordered operator labelings, canonicalize by sorting child signatures, and compare the resulting defect histograms with positive-multiset recurrence calculations.
- Check Euler split weights, both bounds at every listed defect through 24, arities 2 through 5 and depths 1 through 32. Evaluate those columns at depth $10^9$ by finite differences; this is not direct enumeration. Beyond depth 5 a minimum root cannot enter the tested columns, and each difference term with at least two positive children has degree at most $j-2$. The leading coefficient is checked exactly.
- Compare five orbit histograms computed by closure under actual adjacent subtree swaps with a separate symmetric-power cycle index. The total counts are 1,806, 240, 10, 18 and 28 for the specified arity/depth pairs.
- Check 96 rational one-step envelope cases through defect 60 at the lower cutoff, near upper slack saturation, and at depth $10^{16}$. These tests charge every ordered higher split and the full minimum-root upper bound. Explicit negative controls test the effects of omitting a minimum root or an identical-pair correction.

The finite computations supplement the [written argument](paper.tex); neither the uniform estimates nor the asymptotic are inferred from tested data.
