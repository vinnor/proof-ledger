# A four-block directional counterexample for arbitrary quadrics

**Disproved. Written proof with exact Python checks.** This refutes the
arbitrary-quadric variant $\mathrm{D1}^{\mathrm{gen}}(4)$ in
[Prabha and Pattekar, arXiv:2612.27459v1, §5, immediately after
Conjecture 5.1](https://arxiv.org/html/2612.27459v1#S5).

The proposed inequality compares
$\|\ell_e abc\|^2+\operatorname{per}\operatorname{Gram}(a,b,c)$ and
$\operatorname{per}\operatorname{Gram}(\ell_e^2,a,b,c)$ for a unit
direction $e$ and arbitrary complex homogeneous quadrics $a,b,c$,
with the Fischer norm. The [proof](paper.tex) gives rational
coefficients in dimension $131075$, with each of the three quadrics
of rank at least $131072$. The full difference of the left and right
sides is exactly $-366077/4096$.

The witness shares a scaled sum of squares over $131072$ coordinates;
the direction is an unused coordinate, as in the source's
Proposition 5.3(b). There is no limit or rounding. This does not
contradict the product-restricted $\mathrm{D1}(4)$, the case with a
rank-at-most-two input, or the classical Marcus block-permanent
inequality. No five-block or minimal-rank or dimension claim is made.

Run the exact [checker](verify.py) with ordinary Python 3:

```sh
python3 -B verify.py
```

It uses rational arithmetic and checks the witness through compressed
moments; the written proof justifies the orthogonal-coordinate
reduction to its three-by-three Gram computation. See the
[scope, credits and audit](AUDIT.md). No Lean verification is claimed.
