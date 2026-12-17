# Magic positivity for weighted graph associahedra

**Written proof with exact Python checks.** The result is not formally verified. The proof does not depend on the computations.

[Feihu Liu, Xin-Bei Liu, Xue Yan and Chen Zhang, *A Matroid Approach to the Magic Positivity of Generalized Permutohedra*, Conjecture 4.3, p. 20](https://arxiv.org/pdf/2612.20745v1#page=20) asks about every finite simple graph $G$ on $[n]$. Take **all** nonempty sets $I$ inducing connected subgraphs and choose any positive integer weight $y_I$ for each one. Put

$$
P=\sum_I y_I\operatorname{conv}\{e_i:i\in I\},
\qquad d=\dim P=n-c(G),
$$

where $c(G)$ includes isolated components. Then the Ehrhart polynomial has an expansion

$$
|tP\cap\mathbb Z^n|=\sum_{j=0}^d a_j t^j(t+1)^{d-j}
\quad(t\in\mathbb Z_{\ge0}),\qquad a_j\in\mathbb Q_{\ge0}.
$$

This includes disconnected graphs, cycles with all weights one, and the point case. The separate matroid Conjecture 4.4 is not asserted.

## Why the edge summands matter

Individual terms of the transformed lattice count can have negative coefficients. The [paper](paper.tex) uses the edge directions inside every larger connected set to model the remaining choices by linear matroids. A common family of incidence varieties provides nonnegative multiplicities for a regrouping of the signed terms. The proof rules out unwanted intersections where a diagonal scaling develops zero coordinates.

## Reproduction

Run the [checker](verify.py) from this directory with Python 3.10 or newer, standard library only:

~~~sh
python3 -B verify.py
~~~

For all 75 labelled graphs of orders 1 through 4 under two weight rules, it compares the expansion with 490 lattice counts. It checks inversion and regrouping also for the unit-weight cycles of lengths 5 and 6, for 56,120 coefficient checks in the inversion overall. The larger cycles are not lattice-enumerated. Neither the intersection numbers nor the general theorem are certified by these tests.

See the [audit](AUDIT.md) for prior work, the boundary issue, the weight rules and negative controls.
