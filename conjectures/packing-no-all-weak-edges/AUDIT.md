# Sources, scope and exact checks

## Prior art and attribution

Brešar, Klavžar, Rall and Wash, [*Packing chromatic number under local changes in a graph*](https://arxiv.org/pdf/1608.05577), §2, Theorem 2.3 and the paragraph immediately following it (PDF pp. 6–7), exhibit a drop of two at a particular edge and suggest nonexistence when **all** edges are weak. Their conclusion (PDF p. 10) distinguishes those quantifiers. The single-edge drop of two is not the contribution here.

Brešar, Ferme, Klavžar and Rall, [*A survey on packing colorings*](https://doi.org/10.7151/dmgt.2320), p. 964, Problem 9(ii), asks the existence question explicitly. The degree bound in the original paper's Corollary 2.4 does not restrict it. Problem 9(i) concerns attainment of a different lower bound, and the survey's Conjecture 10 concerns a simultaneous subdivision.

The graph and its arc-transitivity predate the coloring result. In Thomson and Zhou, [*Frobenius circulant graphs of valency six, Eisenstein–Jacobi networks, and hexagonal meshes*](https://arxiv.org/pdf/1205.5877), Theorem 2 and Example 1, setting k = 3 gives n = 3k² + 3k + 1 = 37 and steps ±1, ±10, ±11. This is their TL₃₇, isomorphic to the HARTS hexagonal mesh H₄ and the Eisenstein–Jacobi graph EJ₄₊₃ρ. The diameter and edge symmetry of the original graph are not new. Our proof uses them only to reduce the exact packing calculation to two graphs. Thomson and Zhou's Example 1 traces the underlying geometric circulant family to J. L. A. Yebra, M. A. Fiol, P. Morillo and I. Alegre, *The diameter of undirected graphs associated to plane tessellations*, Ars Combinatoria 20-B (1985), 159–171; see their reference [35]. They also credit earlier triple-loop network and HARTS work.

The general singleton-tail reduction is not new either. Fran, Yudhi and Raventino, [*Packing Chromatic Numbers of Six Fan-Based Graph Families*](https://www.sciencetechindonesia.com/index.php/jsti/article/view/2885/746), Science and Technology Indonesia 12 (2027), 69–84, [DOI 10.26554/sti.2027.12.1.69-84](https://doi.org/10.26554/sti.2027.12.1.69-84), Definition 2.5, Lemma 2.7 and Corollary 2.8 (pp. 70–71), use the maximum total size μ of disjoint low-index packings. For diameter d and μ = μ_(d−1) < n their formula is χρ = n − μ + d − 1. They also attribute the diameter-imposed singleton bound to Urenda et al. (2022), *Packing Chromatic Number of the Join of Some Classes of Graphs* (their Lemma 2.3). The independent computations here establish μ = 13 and 17 respectively by individual capacities and simultaneous disjoint attainment, not by treating the separate capacities as inherently compatible. Their fan-family results do not give these values or establish the all-weak-edge property of the mesh.

A separate literature screen (28 December 2026) traced citations to the original article and the survey. It examined OpenAlex works W2527648042 (53 ordinary and 57 XPAC records) and W3017968798 (59 ordinary and 63 XPAC records), the corresponding Semantic Scholar citing records (58 and 52), and OpenCitations (31 and 25). Searches across GitHub code and issues used the original title/arXiv ID, weak edges, packing chromatic subdivision, circulant and HARTS variants, and included mathematical problem catalogues. The screen uncovered the inherited graph and singleton-tail arguments credited above, but no earlier solution of the all-weak-edge question or exact packing values for this graph and its single-edge subdivision. This is a bounded literature check, not proof of absolute priority or comprehensiveness.

## Independent mathematical check

The finite counts below were also obtained by a different computation: use Floyd–Warshall for the distances and join distinct vertices at distance at most the label in a conflict graph. Let P(F) be its independent-set polynomial. Splitting independent sets according as a pivot v is absent or present gives P(F) = P(F − v) + zP(F − N[v]), with P(empty) = 1. The degree is the capacity, the leading coefficient counts maximizers and evaluation at one gives the total. This recurrence and the increasing-sequence enumeration in the companion checker gave identical counts.

| Graph | Label | Capacity | Maximizers | All classes, including empty |
|---|---:|---:|---:|---:|
| Original | 1 | 9 | 2553 | 224110 |
| Original | 2 | 4 | 296 | 1444 |
| Subdivision | 1 | 10 | 1393 | 390838 |
| Subdivision | 2 | 5 | 22 | 1882 |
| Subdivision | 3 | 2 | 16 | 55 |

Independent checks tested that recurrence against direct subset counts on every labeled five-vertex graph and compared the distance matrices and transported colorings on each of the 111 subdivisions. The upper bound does **not** follow from the capacities alone: the disjoint witnesses in the paper attain them together. Distinct high labels complete each coloring.

## Reproduction and controls

The standalone checker rebuilds the graphs from their modular differences, computes the two representative distance matrices by breadth-first search, and enumerates all feasible sets one increasing sequence at a time. It checks both complementary bounds and tests adjacency preservation of the explicit maps to all 111 separate subdivisions. It uses exact integer operations and does not sample graphs to justify universal claims.

The endpoints 0 and 1 have distance 1 before and 2 after subdivision. The distance from 2 to 36 changes from 3 to 4: those two vertices can share label 3 only in the latter graph. Replacing the required subdivision with a triangle by retaining the original edge invalidates the displayed 24-color assignment. These controls concern the certificate, not arbitrary changes of the graph. There is no Lean proof or minimality claim.
