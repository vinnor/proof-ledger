# The two-star threshold for star-complemented families

**Proved. Written proof with exact Python checks.** This answers [Yang Huang, *Star-complemented families: From local covers to unions of stars*, Question 8.3, p. 23](https://arxiv.org/pdf/2612.24373v1#page=23).

For each integer $k\ge3$, let $N(k)=n_0(k,1)$ be the least threshold such that for every $n\ge N(k)$, a $k$-uniform family on $[n]$ whose disjoint neighborhood at every member is empty or has a common point has size at most $\binom nk-\binom{n-2}k$. Equality must hold exactly for the unions of two full stars with distinct centers.

The ratio $N(k)/k$ converges. Its limit $V$ is strictly larger than $120/59$ and at most $1+\sqrt2$. The [proof](paper.tex) gives its exact value as an absolutely convergent series of rational numbers: at precision $j\ge1$, a specified finite cube search produces a rational grid point $z_j$ with $0\le V-1/z_j\le (55/192)2^{-j}$. The search dimension is prescribed before the search and does not depend on unknown values of $N(k)$. This is an effective value, not a practical decimal algorithm or an elementary closed form.

Transfer from biased cubes gives the lower asymptotic bound. To recover uniqueness in the uniform problem, the proof handles competitors that tie the two-star size but are not two stars. To compute the limit, it compresses a biased witness to bounded dimension while retaining its local disjoint-neighborhood condition.

See the [scope, prior work, and audit](AUDIT.md). Run the [finite checks](verify.py) with Python 3.10 or later, standard library only:

~~~sh
python3 -B verify.py
~~~

The checker proves the explicit rational block bound and tests small cube and uniform models, shadows and rounding. It does not run the immense cube searches, prove the analytic inequalities or address Question 8.4.
