# Audit: maximum packing of diametral paths

## Exact question

[Farley and Ekim, v1, pp. 1–2](https://arxiv.org/pdf/2606.27451v1#page=1) define #TDDP by maximum size, not by a fixed list of terminal pairs. [Section 5, p. 19](https://arxiv.org/pdf/2606.27451v1#page=19) asks about polynomial time on several classes. The theorem here answers the bounded-treewidth part and implies the outerplanar case. Width means ordinary treewidth; bags need not induce connected graphs. Diameter, maximum degree and the optimum are not parameters of the algorithm. The singleton receives one path, as in the source's Theorem 2.

## Independent review of the underlying argument

An independent blind review of the source-label method found no blocking mathematical issue. The following are its substantive checks, not a claim of formal verification or a review of every line of the revised implementation.

- **Hidden connectivity.** The original-graph distance layers for one label have equal size because successive layers are perfectly matched. The zero layer has size at most one. This excludes cycles, disconnected fragments, duplicate starts and labels of insufficient eccentricity. Conversely every prefix of a chosen geodesic is shortest. Cross-edges between distinct paths need not be selected.
- **Absent sources.** Labels are global identifiers. A table does not have to coordinate separately with the vertex named by a label: all constraints tested before completion involve one vertex or one processed edge. Replacing the interior by a better realization with identical boundary records preserves every outside test. At completion the layer argument forces the source itself to carry that label.
- **Separators.** Subtrees of a join overlap precisely on the bag, with disjoint edge assignments. Bag labels, even unused ones, must agree. Degrees add, but scores count interior vertices only. The unique highest occurrence of a vertex ensures its incident edges are processed before its final forget.
- **Countertests.** Restricting available labels to a bag's own vertices can lose the only diametral path of a three-vertex path split at its centre. Counting at introduction instead of forget can double-count a start introduced in both branches, even on a single edge. Both decompositions are in the test set.
- **Time and reconstruction.** At most $(4(n+1))^{w+1}$ states per bag suffice. A quadratic scan in this state count at joins is still polynomial for each fixed width. An attaining predecessor choice at each table entry recovers all arcs. [Bodlaender (1996)](https://doi.org/10.1137/S0097539793251219) supplies construction, not just recognition, at fixed width. The degree of the polynomial is not claimed independent of width.

## Prior art and attribution

The initial literature screen (2026-12-13 UTC) included arXiv, DataCite, OpenCitations, author pages, Hexagon, Palomar and public proof catalogues. It was bounded: direct forward-citation queries at OpenAlex and Semantic Scholar were rate-limited. The 2026-12-14 UTC manuscript check revisited arXiv v1, title and identifier searches, disjoint geodesic and isometric path variants, the [OpenAI catalogue](https://github.com/openai/math/blob/main/CONTENTS.md) and the [solved-conjectures catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md). No exact resolution was identified in these checks. This is not an assertion of exhaustive coverage or priority.

- Farley and Ekim treat 2-paths and threshold graphs and prove a structural bound for proper interval graphs. These do not cover arbitrary fixed treewidth.
- [Chakraborty, Defrain, Foucaud, Mari and Tale (WG 2026)](https://doi.org/10.4230/LIPIcs.WG.2026.11), [full version, §3](https://arxiv.org/pdf/2508.05448v2#page=8), give an XP method for **minimum isometric path partition**. It uses terminals and traces. Covering every vertex by unrestricted shortest paths with as few parts as possible is a different objective. The two seven-vertex examples in the manuscript show that its optimum alone cannot determine #TDDP. A potential adaptation of that method is not ruled out.
- [Isometric path cover](https://arxiv.org/abs/2610.22010) allows overlap and requires coverage. Shortest-path algorithms for fixed prescribed pairs do not by themselves optimize over arbitrarily many free endpoint pairs. The stronger structural hypotheses in [arXiv:2610.41974, Theorem 1.1](https://arxiv.org/pdf/2610.41974#page=6) must not be conflated with ordinary treewidth.

## Exact finite checks

Run `python3 verify.py` without `-O`. Arithmetic is integral. The dynamic program uses BFS distances and validated supplied decompositions. To ease testing it carries an attaining arc tuple instead of backpointers. Separately, Floyd–Warshall and simple path enumeration produce the vertex masks of all diametral paths. Exact set packing on these masks gives the optimum. An additional check reconstructs paths from the selected arcs, testing disjointness, adjacency, endpoint distance, length and count.

The 350 comparisons comprise all 44 connected labelled graphs on one through four vertices; 146 six-vertex graphs with two hubs and four independent leaves, each tested under two roots; two separator countertests; paths on 7, 16 and 32 vertices; cycles on 3 through 10 vertices; and a triangle with a pendant edge. In the hub family each leaf chooses any nonempty subset of the hubs as neighbours, the hub edge is optional, and disconnected cases are discarded. Of these graphs 124 have optimum one and 22 have optimum two.

The two deleted-matching examples on seven vertices are **oracle only** for the packing numbers. Their partition numbers are proved in the manuscript. The witness validator rejects a nongeodesic path, a short path, a shared centre and a repeated path. No test implements the general decomposition finder or certifies the asymptotic bound.
