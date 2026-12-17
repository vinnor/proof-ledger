# Local spanning sets and the Snapper magic transform

**Proved. Written proof with exact Python checks.** This answers [Conjecture 4.4, p. 20](https://arxiv.org/pdf/2612.20745v1#page=20) in Feihu Liu, Xin-Bei Liu, Xue Yan and Chen Zhang, *A Matroid Approach to the Magic Positivity of Generalized Permutohedra*.

Let $F_1,\ldots,F_n$ be a multiset of flats of rank at least two in a matroid $M$. Set $\Lambda_i=\{j:F_j\subseteq F_i\}$ and
$$
D=\left\{a\in\mathbb Z_{\ge0}^n:
\sum_{j\in I}a_j\le\operatorname{rk}_M\left(\bigcup_{j\in I}F_j\right)-1
\ \text{for every nonempty } I\subseteq[n]\right\}.
$$
For each $i$, suppose there is a set $J_i\subseteq\Lambda_i$ of size $\operatorname{rk}_M(F_i)-1$ with $\mathbf1_{J_i}\in D$. The witnesses may differ, and equal flats keep distinct indices.

For **every** positive integer weight vector $y$, the Snapper polynomial of the pair $(M,\sum_i y_i\Delta_{F_i})$,
$$
\chi(q)=\sum_{a\in D}\prod_i\binom{qy_i+a_i-1}{a_i},
$$
has nonnegative coefficients in the basis $q^j(1+q)^{d-j}$ for $0\le j\le d=\deg\chi$. Here $\Delta_F$ is the coordinate simplex on $F$. The formula is the usual loopless one; deleting loops from every flat leaves the combinatorial statement unchanged.

The [written proof](paper.tex) treats arbitrary matroids. It first realizes the entries of a binomial inversion as intersection numbers over the complex numbers. It then counts them by weighted flags and extends the identity to matroids with no complex representation. A signed decomposition by itself would not preserve the required sign.

See [scope, prior work and independent checks](AUDIT.md). Run [the finite controls](verify.py) with Python 3.10 or later, standard library only:

```sh
python3 -B verify.py
```

The checker compares direct interpolation with the inversion on 35 locally eligible cases and four additional cases eligible only after splitting weights. It also checks 2,292 abstract support families and detects a negative coefficient when the local hypothesis is removed. These finite calculations are not a formal verification of the general proof.
