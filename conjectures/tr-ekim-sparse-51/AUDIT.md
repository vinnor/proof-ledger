# Audit: the sparse-set threshold

## Original scope and prior work

The [journal paper](https://dml.cz/bitstream/handle/10338.dmlcz/153713/MathBohem_151-2026-3_4.pdf) defines sparsity on p. 386 and the threshold and extremality on p. 389. Conjecture 5.1 on p. 403 agrees with [arXiv:2406.03290v2](https://arxiv.org/pdf/2406.03290v2), pp. 2, 5 and 19. The degree bound is inclusive and measured **inside** the chosen set. There is no minimum degree, connectedness or bipartiteness assumption. Substituting $i=j-k$ gives exactly $k+2\le j\le 2k$ and the threshold $2j-k-1$ in that range.

Demirci, Ekim, Gimbel and Yıldız, [arXiv:1912.03705v1, Theorem 5.5, p. 18](https://arxiv.org/pdf/1912.03705v1#page=18) ([journal version](https://doi.org/10.1016/j.disopt.2021.100673)), already give the bipartite threshold $R_k^{\mathrm{BIP}}(h,j)=2j-1-k$ for $k\ge2$, $k+2\le j\le2k$, and dense target $h\ge2k+3$. There is no $k$-dense $h$-set in a bipartite graph in this range: such a set would put at least $k+2$ vertices on one side, a vertex of which misses at least $k+1$ others. Their obstruction $K_{j-k-1,j-1}$ is exactly $K_{i-1,k+i-1}$ under $j=k+i$, and $2j-1-k=k+2i-1$. This prior exact formula is for bipartite graphs, not for all triangle-free graphs.

Ekim, Erdem and Gimbel restate the obstruction on p. 403. Their Theorems 3.3, 3.7 and 3.8 give $i=2,3,4$ respectively for triangle-free graphs. Their Table 1 includes $i=5$ for $k=5,6,7$ and $i=k=6$. The general argument does not infer a formula from the table or settle the separate observation on extremal counts. Searches by title, authors, preprint identifier and threshold formula did not locate a previous general solution; this is not a priority claim.

## Independent challenges to the proof

An independent mathematical review of the exchange argument checked ties, both kinds of pairs in the replacement set and both endpoints. The following points explain why the qualifications matter.

- The independent $k$-set is needed only in the high-degree branch. For example, the eight-cycle has no independent five-set, yet any seven vertices work for $k=5,i=2$.
- A minimizer can fail. In $K_{i,k+i-1}$ with the fixed vertices in the larger part, a minimum uses just one vertex from the smaller part. The proof uses minimality only to compare degrees into the **same** set $C$. Each comparison counts edges from the added vertex to $C$, not the possible edge between the removed vertex and its replacement.
- Every pair in $R$ has at least $k+3-i$ common neighbours in $C$. This covers pairs containing the removed vertex and pairs of outsiders. For $i=2$ both vertices see all of $C$; for $i=k$ the overlap is still at least three. The repaired set need not minimize the edge count.
- The lower example rules out all smaller forcing orders by monotonicity under restriction to induced subgraphs. It need not be unique: Theorem 3.7 also gives the example obtained by deleting one edge for $i=3$.

## Finite checks and their limits

[verify.py](verify.py) uses only integer arithmetic and finite sets. Run without optimization; the checker rejects disabled assertions.

1. For $(k,i)=(2,2),(3,2)$, filter all labelled simple graphs by a triangle test on triples. The 388 and 5,789 triangle-free graphs respectively pass both a direct subset existence test and the proof construction.
2. For all 28 pairs $2\le i\le k\le8$, check every target-sized subset of $K_{i-1,k+i-1}$ (111,069 subsets in total). At the upper order, test every positive complete bipartite split up to interchanging parts, force the repair on $K_{i,k+i-1}$, and test twelve seeded triangle-free constructions per pair.
3. In construction tests the checker uses one choice of fixed neighbours and one minimizing extension, not all tied choices. For that extension it checks every overloaded vertex, each possible one-vertex replacement, both types of pairs when present, and the final induced degrees.
4. Six negative controls: the join of an independent pair and a triangle fails without triangle-freeness; $K_{3,4}$ fails for $k=2,i=3$; two single-edge additions to $K_{3,5}$ separately break the two pair types even with a minimizing extension; two triangle-free examples invalidate repair without minimality. A separate check confirms nonuniqueness for $i=k=3$.

The unbounded result rests entirely on [the proof](paper.tex), not on an extrapolation from these tests.
