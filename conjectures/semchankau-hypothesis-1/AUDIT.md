# Audit notes: Semchankau, Hypothesis 1

## Source and prior work

- [Semchankau, arXiv:2010.04490v1, §2, pp. 2–3](https://arxiv.org/pdf/2010.04490v1#page=2) supplies the numbering, the compression definition and the quantifiers. The [journal article](https://doi.org/10.1134/S0001434617090097) is indexed under [A. S. Semchenkov](https://www.mathnet.ru/eng/mzm11248). The positive result for deletion fractions strictly between 3/4 and 1 is compatible with failure at 1/32.
- The input and output are equally indexed sets. The matrix construction on p. 3 requires distinct natural coordinates. A constraint on homogeneous equations alone would allow the constant map, so this convention matters. The implication is forward only, with a designated middle index. Our proof needs neither monotonicity nor reflection of progressions. It works even if injectivity is relaxed to noncollapse on each nonconstant three-term progression.
- [Conlon and Gowers](https://arxiv.org/abs/1603.01734) study Freiman homomorphisms on random subsets of cyclic groups. Preserving all equal pair sums is stronger than preserving midpoints. A lower bound restricted to such stronger maps, or to deletion-free inputs, would not suffice here. We do not make a priority claim or draw a conclusion about the maximum size of a progression-free subset.

## Mathematical audit

An independent review of the original argument checked the rigidity proof, the deletion budget, the slope equation and the distinction between compression and unrestricted labelings. These notes explain the checks, not a certification of this edition.

1. **Comparing increments.** Two starts $i,j$ of length $h$ permit comparison only when $(i+j+h)/2$ is an actual surviving point. Both forward midpoint equations then have the same right-hand side. If one pair is constant its equation is automatic. No values at omitted points are used.
2. **Unit increments.** For $d$ holes and $m\ge10d+4$ there are at least $m-1-2d$ unit starts. Given two starts of the same parity (possibly equal), at least $\lfloor(m-1)/2\rfloor\ge5d+1$ opposite-parity comparison indices are available. Each hole excludes at most four: one per required role. Comparing via one intact start proves equality within each parity; repeating the initial start provides a link across parities.
3. **Longer increments.** For $2\le h\le d+1$, the prescribed parity leaves at least $\lfloor(9d+3)/2\rfloor>4d$ choices. The same four-role exclusion count guarantees a comparison with a step that splits into two surviving steps of lengths $h-1$ and 1. Induction then handles every possible gap between successive surviving points.
4. **The set and its budget.** Put $r=(t+1)/2$. Since $t$ and $r$ are coprime, the long-step progressions share exactly $tr,2tr,3tr,4tr$, all outside the unit-step progression $[4t]$. The latter meets them in four and seven points respectively. Thus $N=12t-15$; the proof only needs $4t\le N\le12t$. At most $D\le3t/8$ deletions occur. Each progression separately has at most $D$ holes and $4t-10D\ge4$. At least one consecutive triple survives on the first progression since $3D<4t-2$. This forces its integer slope $a$ to be nonzero.
5. **A surviving comparison at two scales.** The five values $i,ti,i+t,t(i-1),ri$ for $2\le i\le3t$ each depend injectively on the index in their own role. Even with overlaps, deletions spoil at most $5D<3t-1$ indices. At an intact index the two midpoint equations imply that the slope on the second index set equals $ta$. Its extreme surviving indices differ by at least $4t-D-1\ge3t$. The diameter is therefore at least $3t^2\ge N^2/48$.
6. **Quantifiers.** Along this unbounded sequence of sizes the same deletion fraction works. For every subpolynomial factor, the proposed segment eventually has length strictly below the diameter bound, irrespective of rounding.

## Exact finite checks and their limits

[The checker](verify.py) uses only integer arithmetic and exact fractions. Assertions must be enabled.

- For interval lengths 4, 14 and 24 it exhausts all allowed omissions, respectively 1, 15 and 301 patterns. The rational rank of the midpoint matrix is at least its rank modulo 101 (a nonzero minor modulo 101 is nonzero over the integers). Constants and the identity are linearly independent rational solutions, giving the matching upper bound of two less than the number of points. A surviving consecutive pair makes the slope integral for integer labels.
- For $t=17,19,31,51,101$ it checks the three overlaps, all 652 bridge indices, per-value incidence, the exact step ratio and the inequalities. At each size it removes the maximum allowed number of points in three ways: largest values first, initial bridge midpoints, and greedily by live incidence. It checks the remaining triples, bridges and index span. For $t=17$ it additionally enumerates all $1+189+\binom{189}{2}=17{,}956$ deletions of size at most two, not every deletion up to the full budget of five.
- On the 189-point example the reversed labels $123-x$ preserve all midpoint equations and span 1155. A one-label perturbation breaks an equation. Constant labels preserve all the equations but collapse progressions. The distinct rational labels $x/17$ also preserve them but span only $1155/17<189^2/48$.
- The set $\{1,3,7,9\}$ has no nonconstant progression. Its labels $0,1,2,4$ need not preserve the equality of the pair sums. Restoring 5 would impose both midpoint equations.

Only the written proof treats all admissible deletions at every odd $t\ge17$.
