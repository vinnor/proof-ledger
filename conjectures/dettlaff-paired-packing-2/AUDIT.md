# Audit notes: paired domination versus 3-packing

## Scope and prior results

The source is [Dettlaff, Gözüpek and Raczek, arXiv:1911.04098v1](https://arxiv.org/pdf/1911.04098v1), pp. 1–2 for the definitions and p. 13 for §5, Problem 2 ([journal edition](https://doi.org/10.1007/s10878-022-00873-y)). The question concerns **minimum** paired domination and **maximum** distance-at-least-four packing in classes beyond trees. The theorem works on the whole isolate-free domain; one can restrict its output to any such class. Neither the templates nor intermediate choices are required to lie in a particular subclass.

- A dominating set must induce a graph containing a perfect matching, not necessarily a matching itself. An isolate could be neither dominated from outside nor matched inside. No connectivity hypothesis is added.
- This is not the ordinary domination comparison in Problem 1, the distance-at-least-five packing in Problem 3, or the upper paired domination parameter (maximum size among inclusion-minimal paired dominating sets).
- The lower bound and tree equality are prior results of [Brešar, Henning and Rall](https://pure.uj.ac.za/en/publications/paired-domination-of-cartesian-products-of-graphs/), also identified on p. 2 of the source. The proof rederives the bound and does not use a complexity assumption. A source and terminology check found no equivalent general interval characterization in the works examined; that observation does not establish priority.

## Independent mathematical checks

An independent review of the underlying argument checked the inclusion directions, strict extrema and endpoint cases. The following are useful ways to test the proof.

1. The neighborhoods covered by two matching edges may overlap. Counting packed vertices by **covering**, not partitioning, is sufficient. Conversely the closed neighborhoods of distinct packed vertices must be both disjoint and anticomplete. Disjointness alone would permit a path of length three.
2. The lower and upper certificates are chosen separately. In the six-vertex example in the paper one double star meets both bags. No alignment condition can be imposed on the choice of comparable templates in the interval theorem.
3. With an empty core the choice of marks can be nonunique. The maximality proof instead uses the diameter of two cliques after adding a bridge. With a nonempty core all unmarked vertices have eccentricity at most three, so destruction of the unique size-$k$ packing suffices when $k\ge2$.
4. Inclusion extrema are not edge-count extrema in general. The graph of two disjoint triangles is maximal in layer $(6,2)$ but falls one edge short of the largest size. In the missing-edge count the coefficient $k-2$ vanishes for two bags, so one bag may grow without losing optimality. For $n=2k$ the only members are perfect matchings.

## Finite checks and limits

[verify.py](verify.py) runs without network access or external data. It uses integer vertex and edge masks. For each labeled graph of order zero through six it rejects isolates, or computes the two parameters by vertex-subset enumeration. Matchability pairs the first remaining vertex with each available neighbor in turn. Three successive neighborhood expansions implement the distance cutoff.

For each positive layer the checker independently generates forests from matchings and attachments, and upper templates from marked sets and part assignments. It compares the intersection of their upward and downward closures with the directly computed layer. Dynamic programming on all edge masks, including nonmembers, detects arbitrary strict subgraphs and supergraphs in the layer. Both extremal families, the entire set of edge counts and both endpoint families are checked.

| Order | Packing number | Members | Minimal | Maximal | Most edges |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 100 | 30 | 70 | 70 |
| 6 | 1 | 21,844 | 216 | 1 | 1 |
| 6 | 2 | 3,970 | 330 | 565 | 555 |
| 6 | 3 | 15 | 15 | 15 | 15 |

The last column counts graphs, not edges. Across orders zero through six, **26,632** graphs satisfy equality, including the order-zero graph.

The five-cycle and a triangle with a leaf at each vertex both give $(\gamma_{\rm pr},\rho_3)=(4,1)$, strict inequality. Adding the chord $02$ to the path $0,1,2,3,4$ moves from $(4,2)$ to $(2,1)$, showing why maximality is layer-specific. Two eight-vertex upper templates for $k=3$ have ten and nine edges respectively; adding any missing edge to either drops the packing number below three. No exhaustive claim above order six is made for this script. These checks supplement the written proof. They are not a formal kernel verification.
