# Audit of the four-leaf theorem

This is a written proof with finite Python checks. The argument in [paper.tex](paper.tex) establishes the unrestricted statement; no finite search or field-specific computation is used as a substitute.

## Source alignment

[Civan, Deniz, Duginov and Yetim, Question 36](https://arxiv.org/pdf/2410.15213v1#page=17) fixes the tree **on all of** the first shore and requires each second-shore neighbourhood to induce a subtree. The universal quantifier is over all such graphs for that tree. Only the induction enlarges this class to allow subtree traces on subsets of host points. The converse constructs a graph using every point of the given tree, not just a counterexample on one particular five-leaf tree.

The invariant is regularity of the independence complex of the one-subdivision ([Definition 8](https://arxiv.org/pdf/2410.15213v1#page=4)), not the shifted edge-ideal invariant. The partition counts bicliques of vertices. Their two positive shore sizes on [p. 3](https://arxiv.org/pdf/2410.15213v1#page=3) leave no numerical minimum for an input with an isolate. The host condition does not exclude such inputs. The proof gives the exact strict domain (no isolates) and the all-input extension separately: singleton parts cost one each, and only isolates need them in a suitably chosen optimum. It does not allow larger edgeless parts. The empty induced complex on no vertices supplies index zero, so edgeless inputs have regularity zero. Interpreting an absent partition as infinite cost would instead defeat an all-input equality, for example with an empty second shore if permitted.

## Prior art

The source gives the general lower bound (Theorem 1), equality for chordal bipartite graphs (Theorem 3), and the path-host case by inclusion. It also points out the ten-cycle gap just before Question 36. Neither the chordal result nor that single gap classifies host trees. Question 37 asks a different question about biconvex graphs. The proof uses the subdivision duality of [Csorba](https://doi.org/10.37236/77) and combinatorial Alexander duality as in [Björner and Tancer](https://arxiv.org/abs/0710.1172); the degree and sign calculation is included.

A bounded search on 13 December 2026 compared the source identifier, title, authors and the tree-convex regularity / biclique partition question with author listings, bibliographic indexes and public solution catalogues, including [OpenAI Math](https://github.com/openai/math) and [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures). It found no separate solution to this exact classification. Index coverage and negative searches cannot establish priority.

## Independent mathematical review

An independent review of the underlying argument checked the following points. This summary records the reasoning, not a formal certificate or a verification of this edition's bytes.

1. Deleting an old vertex alone leaves pendant points, whereas deleting its closed neighbourhood leaves the subdivision of the smaller graph. Charging a pendant point at its support removes that support and the incident points; the other pending supports survive. Restoring the charged set and the original vertex costs one star or singleton. This both forces the partition drop under every old-vertex deletion and rules out witnesses omitting any old vertex. The edge points need not all survive.
2. The closed stars at the remaining edge points have conical intersections; their union meets the old simplex in the Alexander dual. Complementation with the sign from the sum of the zero-based vertex labels gives cohomological degree $n-1-j$ for regularity index $j$, without assuming characteristic two. In relative degree one, each pair of missing cross edges with a common endpoint is identified by a triangle. The resulting edge components map to the same nonzero difference of shore components, so a nonzero absolute class requires two edge-bearing components. They yield a two-part partition, contradicting the required gap.
3. Minimality is used only in the hereditary class of traces. Incomparability excludes retained points on terminal arms, including the first fork. In the end six-cycle argument the two internal leaf parts after deletion are distinct. A mixed part keeps its outside vertices with the attachment, so the re-partition does not discard exterior coverage. The interval ranks then force overlapping triples even when the trunk has only two points.
4. The alternating stars on an odd trunk split each even point/column pair. After deleting the first trunk point no part has more than four vertices, and the two disjoint parts meeting the exceptional tips each have at most three. The resulting lower bound matches the explicit pre-deletion upper bound, contradicting strict decrease.
5. On five chosen leaves the remaining core is connected and nonempty. Three parts would each have to meet a chosen leaf; each could then cover at most three marked vertices. The common core collapses simplicially to a fixed marked leaf in the independence complex. This retraction, not merely containment of an induced ten-cycle, protects the degree-two class and yields a witness on the entire subdivision in degree $n-4$.

## Reproducible controls

Run `python3 -B verify.py` with assertions enabled. The program uses no third-party dependencies or downloaded data.

- Over the field of three elements, signed augmented boundary reduction tests every nonempty induced mask of the subdivision of the complete two-by-three graph (2,047 masks). Selecting the edge points and maximizing over induced masks gives the regularity for all 64 labelled two-by-three graphs, including isolates. It agrees with order minus the exact vertex partition optimum; the counts by index 0 through 4 are 1, 6, 27, 29, 1. The three-vertex path gives index one.
- Over the field of two elements, the eight-cycle with common core size 0 or 1 and the ten-cycle with size 0, 1, 2 or 3 have second Betti number one and partition numbers 3 and 4 respectively. Core size zero is a bare-cycle control. For sizes 0 and 1 only, direct boundary ranks on the full subdivision give Betti number one in degree $n-4$. This particular witness beats the lower bound only for the ten-cycle; it is not a regularity upper bound. Cutting one marked cycle edge kills the degree-two class on the ten-cycle but not on the eight-cycle. Further controls include a disconnected neighbourhood, isolated vertices, singleton and empty columns and vanishing second homology for the complete three-by-three graph.
- For each trunk length below, the program enumerates connected vertex sets of the host with four tips and two unretained forks, forms traces, and generates distinct column families with incomparable rows and columns, minimum degree two and connected incidence graph. Labels of retained points are fixed; column order is ignored. Exact recursion partitions the vertices using arbitrary positive bicliques and singletons. Whenever the optimum exceeds three, some deletion does not lower it. On each canonical strip of length at least two, deleting point 1 leaves the optimum unchanged.

| Retained trunk points | Families | Partition number : count |
| ---: | ---: | :--- |
| 1 | 16 | 3 : 16 |
| 2 | 13 | 3 : 4, 4 : 9 |
| 3 | 13 | 4 : 12, 5 : 1 |
| 4 | 13 | 5 : 13 |
| 5 | 13 | 5 : 8, 6 : 5 |
| 6 | 13 | 6 : 12, 7 : 1 |
