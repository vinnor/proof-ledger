# Sparse sets in triangle-free graphs: Conjecture 5.1

**Proved by a written argument, with finite Python checks.** A set of vertices is $k$-sparse if its induced subgraph has maximum degree at most $k$. For all integers $2\le i\le k$, the least order forcing a $k$-sparse set of size $k+i$ in every finite simple triangle-free graph is

$$
T_k(k+i)=k+2i-1.
$$

The complete bipartite graph $K_{i-1,k+i-1}$ is extremal: it has one vertex fewer and no such set. This is not a uniqueness assertion.

## Source and proof

Tınaz Ekim, Burak Nur Erdem and John Gimbel, [*Sparse sets in triangle-free graphs*](https://doi.org/10.21136/MB.2025.0079-24), Mathematica Bohemica **151** (2026), 385–405, [Conjecture 5.1, p. 403](https://dml.cz/bitstream/handle/10338.dmlcz/153713/MathBohem_151-2026-3_4.pdf#page=20); also [arXiv:2406.03290v2, p. 19](https://arxiv.org/pdf/2406.03290v2#page=19). They restated the lower obstruction, proved the cases $i=2,3,4$ for triangle-free graphs and reported additional values in Table 1. Demirci, Ekim, Gimbel and Yıldız had already proved the exact threshold for bipartite graphs in this parameter range, using the same obstruction ([arXiv:1912.03705v1, Theorem 5.5, p. 18](https://arxiv.org/pdf/1912.03705v1#page=18); [journal version](https://doi.org/10.1016/j.disopt.2021.100673)).

The [written proof](paper.tex) gives a uniform upper bound. If the graph has degree above $k$ somewhere, fix $k$ independent neighbours there. Add $i$ vertices to minimize the induced edge count. If a vertex still has too many neighbours, comparing each possible replacement with that vertex reveals an independent set of size $i$ disjoint from the fixed vertices. This gives the required extension. The exchange argument and finite checks were developed with AI assistance.

## Reproduction

Run from this directory with Python 3.12 or newer (standard library) and a LaTeX installation with AMS packages, geometry and hyperref:

~~~sh
python3 -I -B -S verify.py
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
~~~

[The checker](verify.py) covers every labelled triangle-free graph on five and six vertices, selected families and seeded examples through $k=8$, all target sets in the corresponding lower examples, and negative controls. See [audit notes](AUDIT.md) for exact coverage and limitations. These are finite checks, not formal verification; the proof is independent of them.
