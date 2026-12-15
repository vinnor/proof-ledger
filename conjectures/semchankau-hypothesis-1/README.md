# Midpoint compression after deletions: a quadratic lower bound

**Semchankau, Hypothesis 1: disproved.** Written proof with exact Python checks. No formal verification is claimed.

[Hypothesis 1](https://arxiv.org/pdf/2010.04490v1#page=2) asks whether deleting at most a prescribed positive fraction of an integer set always lets us relabel its remaining points inside a nearly linear interval. The labels must be distinct integers. Whenever a surviving point is the midpoint of two others, its label must be their midpoint as well. There is no order constraint.

For every odd $t\ge17$, form the union of three progressions of length $4t$ starting at their respective common differences $1$, $t$ and $(t+1)/2$. The union has $N=12t-15$ distinct points. After **any** deletion of at most $N/32$ points, the image diameter must be at least $3t^2\ge N^2/48$. This bound even holds for midpoint-preserving integer labels required only to avoid collapsing a nonconstant three-term progression to a single value.

The first two progressions force affine labels on their surviving indices. The third supplies common midpoints: one surviving configuration equates a jump of $t$ steps on the first progression with a single step on the second. An integer step size cannot be nonzero and arbitrarily small.

- [Manuscript](paper.tex): full proof for all permitted deletions. Run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice.
- [Audit notes](AUDIT.md): interpretation, proof checks, comparison with prior work and limitations.
- [Finite checks](verify.py): run `python3 -B verify.py` with Python 3.12+ and the standard library. Covers 317 interval patterns, 652 midpoint comparisons, 15 full-budget examples, all 17,956 cases with at most two deletions at $t=17$, and controls for the labeling conditions. These finite computations do not replace the proof.

**Scope and credit.** Aliaksei Semchankau posed the question in [§2 of arXiv:2010.04490v1](https://arxiv.org/abs/2010.04490v1). This result concerns compression, not the separate extremal question about progression-free subsets. The project was directed by `vinnor`; AI agents developed and checked the argument and prepared the exposition and tests.
