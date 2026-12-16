# Fixed deletion patterns in weighted subcube partitions

**Proved. Written proof with exact Python checks.** This answers both questions in Jinghua Deng's *Counting subcube partitions with a bound on the dimension*, §6, p. 21: [the general fixed-pattern question](https://arxiv.org/pdf/2612.24354v1#page=21) and [the fixed-distance two-hole question](https://arxiv.org/pdf/2612.24354v1#page=21).

Let $Z_w(A)$ be the weighted sum of partitions of the binary cube $Q_d$ with the specified vertices $A$ removed. Each block is a coordinate face, and a $j$-dimensional block contributes a factor $w_j$. Fix real $W\ge1$ and weights $w_0=w_1=w_2=1$ and $0\le w_j\le W$ for $3\le j\le d$. For fixed $\ell$, put any $A\subseteq Q_\ell$ in a face of $Q_d$ by fixing the other coordinates. Then
$$
\frac{Z_w(A)}{Z_w(\varnothing)}
 = \left(\frac{\sqrt3-1}{d}\right)^{|A|/2}
   \bigl(1+O_{\ell,W}(d^{-1/6})\bigr).
$$
The leading equivalent depends only on $|A|$. The [proof](paper.tex) gives the same estimate with error $O_{M,W}(d^{-1/6})$ for all sets of at most $M$ vertices and any fixed $M$, even when their distances grow. At $M=2$, the two-hole ratio is $(\sqrt3-1)d^{-1}(1+O_W(d^{-1/6}))$ for every fixed integer Hamming distance $a\ge2$. The estimate is simultaneous for $1\le a\le d$, including $2\le a\le\lfloor d/2\rfloor$ with the same relative error as the direct two-hole argument. It does not give exact position-independent ratios or cover unrestricted growing sets.

The proof uses Deng's face estimates, a reflected corner to control the singleton ratio, and a Gram matrix for partitions split by a coordinate cut. After normalization, a deficit inequality assembles the result from smaller patterns.

See the [scope, related results and checks](AUDIT.md). To run the [finite checks](verify.py), use Python 3.12 or later:

```sh
python3 -B verify.py
```

The checker independently reconstructs weighted Gram entries in small cubes and checks the projection and deficit inequalities with exact integers. The general result follows from the written proof, not these finite tests.
