# A logarithmic depth shift for min-plus tree orbits

**Proved. Written proof with exact Python checks.** This answers the growing-defect question about (15) in [J. R. G. Mendonça, *Euler zigzag numbers in symmetry-reduced min-plus evaluation trees*, §5, p. 13](https://arxiv.org/pdf/2612.25142v1#page=13).

On the complete rooted $q$-ary tree of depth $N$, give each leaf value one and each internal vertex either the minimum or the sum of its children's values. Let $A_N^{(q)}(j)$ count assignments up to rooted tree automorphisms with root value $q^N-(q-1)j$. For every fixed integer $q\ge 2$ and every sequence of positive integers $j=j(N)$ with $j\log j=o(N)$,
$$
A_N^{(q)}(j)\sim \frac{E_{j-1}}{(j-1)!}\,N^{j-1},
$$
where $E_k$ counts alternating permutations on $k$ letters and $E_0=1$. No claim is made about the sharp growth threshold or the separate diagonal question (35).

The [proof](paper.tex) bounds the count above and below by its leading monomial with a depth shift of at most a constant times the harmonic number of the defect. Central binary splits leave enough room to absorb higher arities, identical pairs and minimum roots, even at shallow depths. The bound holds simultaneously for all defects.

See the [scope, prior work and checks](AUDIT.md). Run the [finite checks](verify.py) with Python 3.12 or later and no optimization flags:

```sh
python3 -B verify.py
```

The script exhausts small operator assignments, compares independent orbit counts, tests exact recurrence values and bounds, and checks selected large-depth values by finite differences and exact envelope arithmetic. It is not a formal proof; the general estimates and asymptotic follow from the manuscript.
