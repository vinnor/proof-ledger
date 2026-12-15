# Audit notes: perfect-graph defective Ramsey growth

## Scope and prior work

The [preprint](https://arxiv.org/pdf/2107.12031v1#page=10) and [published version](https://pure.uva.nl/ws/files/116321053/Defective_Ramsey_Numbers_and_Defective_Cocolorings.pdf#page=12) agree in Conjecture 3.1. Defect is one, dense size is four, and the graph class is **all perfect graphs**. The step is independent of the sparse size, including size one. An eventual estimate in that size alone would not suffice.

[Ekim, Gimbel and Şeker (2019)](https://doi.org/10.1016/j.disopt.2019.06.001) proved $R(8)=15$. Demirci, Ekim and Yıldız proved $R(9)=19$ and $R(10)=22$ in Theorems 3.2 and 3.3, respectively. Thus steps one and two fail at eight. The bipartite results in their §4 and results for triangle-free graphs have different hypotheses.

We reconstruct the graph $G_5$ of Demirci, Ekim and Yıldız ([Theorem 3.3, Figure 5](https://arxiv.org/pdf/2107.12031v1#page=8)) as the line graph of the Heawood graph, the incidence graph of the Fano plane. The paper verifies the needed lower bound without enumeration. To match the drawing, for lines $a=0,1,\ldots,6$ in order, the figure labels of the edges to points $a,a+1,a+3$ modulo seven are respectively (19, 21, 20), (18, 16, 15), (11, 6, 1), (12, 3, 8), (9, 13, 4), (7, 2, 17) and (14, 10, 5).

A prior-art search on 2026-12-13 UTC covered the source and its citations, arXiv, Crossref, DataCite, OpenCitations, indexed problem catalogues, [OpenAI Math](https://github.com/openai/math) and [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures). A 2026-12-14 UTC source and catalogue recheck also used the source identifier, perfect-graph fixed-step growth and dissociation-number formulations. No earlier resolution of this precise claim was identified in the material examined. This is not an exhaustive priority determination.

## Independent mathematical review and changes

An independent mathematical review of the underlying argument on 2026-12-13 UTC examined the small-step obstruction, the structural cases, decomposition losses and the quantifier order. It supplied a separate derivation of the wheel separation with the hub removed. The review distinguished the line-graph observation after 8.1 from assertion 8.2 of [Chudnovsky, Robertson, Seymour and Thomas](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n1-p02.pdf), and checked complementary appearances separately. This account describes that earlier review, not certification of subsequent changes or external peer review.

Points to check in the [written proof](paper.tex):

- In Appendix A the initial strip system allows a zero-length rung; maximal staircase extension does **not** have to retain its original banister. The local hyperprism and 1-breaker facts use Lemmas 3.5.3 and 3.6.5 of the [April 2015 Chudnovsky–Lo manuscript](https://web.math.princeton.edu/~mchudnov/cliquecolor.pdf). The triangle argument is given for each triangle, not just for some wheel.
- Appendix B applies their attachment Lemma 3.7.1, with the complementary exclusions checked. Its common-edge argument parallels their secured 1-rack argument in Lemmas 3.7.5–3.7.7. It derives separation for routes avoiding the hub in the present class rather than importing Lemma 3.7.11. Deleting the matching alone would leave the route through the hub. The argument deletes the hub too and rules out a common wheel edge and anchored hole before shortening a route.
- This exposition replaces tabulated surplus inputs with an elementary induction giving $3d-n\ge4$ from order four on. Four consecutive groups of ten bags then give surplus at least $16-9=7$ against boundary cost at most six. Order three needs a separate bound. The 21-edge lower example is the line graph of the incidence graph on two copies of the residues modulo seven.
- The estimates count original edges, not virtual edges, when testing moves. In the block windows deleting the cut vertices destroys the triangles; perfection, not preservation of a particular coloring, gives bipartiteness. Sliding windows charge each large block as an end at most twice.
- The proof excludes limiting slope three before inferring that the bad step is sublinear. For each fixed move size, divisibility holds eventually along the failing factorial indices, while the sparse-side index is arbitrary throughout.

## Exact computational checks

[verify.py](verify.py) constructs all inputs from definitions, without downloads, floating point or a stored certificate. It uses explicit failures that also operate under optimized Python.

1. Among all labeled simple graphs of orders zero through six, it tests the four-cycle obstruction and checks perfection on every induced subgraph of the survivors by clique and coloring recurrences. The admissible counts are 1, 1, 2, 8, 54, 536 and 7,192. Direct subset enumeration and a pruned search agree on each sparse maximum; minima by order are 0, 1, 2, 2, 3, 3 and 4. At order four it also compares the obstruction and dense-set definitions on all 64 graphs.
2. It constructs the cubic bipartite incidence root and its line graph, checks their four-cycle exclusions, and finds sparse maximum nine in the line graph. Its perfection follows in the paper from bipartite edge coloring, not an enumeration of induced subgraphs of order 21.
3. It tests the circular selections at even lengths 6 through 200 (optimality by search through 16), path words at orders 1 through 200, both leaf estimates through interior size 200 and the density and interval comparisons.
4. Negative controls include a complete four-vertex graph, a five-cycle, a nonsparse triple, a cyclic wraparound error, the false $5/8$ estimate at length ten and an invalid extension of the surplus bound to triangles.

These checks are finite. They neither establish the asymptotic proof nor constitute formal verification.
