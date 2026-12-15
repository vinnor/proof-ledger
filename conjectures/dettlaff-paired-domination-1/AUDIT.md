# Audit: paired domination and domination

## Source and scope

[Dettlaff, Gözüpek and Raczek, arXiv:1911.04098v1](https://arxiv.org/pdf/1911.04098v1), pp. 1–2 and §5, p. 13, item 1, asks for a characterization beyond trees. The [paper](paper.tex) treats all finite simple graphs without isolates. No connectedness hypothesis is needed. The empty graph also satisfies the criterion under the empty matching convention. The two parameters are minima. A paired set need not induce just a matching. Neither a maximum over minimal sets nor a packing number is involved.

Theorem 1 first treats a **fixed** independent dominating set D. The forbidden configuration detects γpr < 2|D|. The equality class is then obtained by **existence** of a rooting avoiding it. The theorem does not assume the roots are minimum, require a unique rooting or give a polynomial recognition algorithm.

## Prior art and dependencies

- The source paper gives a criterion for trees (Theorem 3) and a complexity result (Theorem 2). Neither is used to infer a criterion for general graphs.
- S. M. Hedetniemi, S. T. Hedetniemi and T. W. Haynes, *Two parameters equivalent to paired-domination* (2014), are credited for γpr = 2γev. See also [Boutrig and Chellali](https://doi.org/10.1051/ro/2023088), discussion before Theorem 11 and reference [2]. That theorem characterizes γev = γ for trees. Here γev counts edges whose endpoints dominate the vertices, not vertices that dominate edges. The edge-list conversion is included in full; rewriting the equality in terms of γev is not the structural contribution.
- Hall's marriage theorem supplies distinct exterior sponsors. The tree selection step is Lovász's shrinking principle, proved in the paper for indexed families. The substantive criterion combines minimal closed neighbourhoods, root restoration, the tight barrier and a partition robust under all owner choices.
- No matching general characterization was identified in the sources above. This is not a claim of priority or an exhaustive bibliography.

## Independent review of the argument

A separate blind review of the underlying mathematical argument checked the following failure modes. This records the scope of that review, not formal certification of the typeset text or software.

1. A covering edge list need not be a matching. Each omitted endpoint is next to a retained one and costs at most one added pair. The added partner is still uncovered, so it cannot already be in use.
2. The interior is defined by **all** listed roots belonging to A. Noninterior probes stay covered by exterior designations even when their edges are reassigned. Probe representatives with identical closed neighbourhoods give identical tests.
3. Minimality of the lost root set forces exactly |A|−1 extras. If an extra touches a lost root it can be designated there. If it joins an exterior root to a nonroot with no nonroot neighbour, one can delete it or restore a root. A singleton loss needs no extras.
4. The alternating search uses full shadows, including lost roots. A free exterior endpoint saves an edge; a free lost endpoint restores a root. Both contradict minimality. A nonempty barrier in the 13-vertex example is required for the displayed partition only. Another partition of the same interior permits an empty one.
5. After the partition is fixed, any owner assignment violating strict expansion on some red blocks allows restoration of their owners. This proves the universal owner quantifier without requiring a single tree to work for all assignments. The decorated family forces tree shapes only in the specified rootings.

## Executable controls and limits

Run `python3 -IB verify.py` without optimization. The program uses the standard library, no network or input files. A successful run ends with `PASS`.

- For orders 0 through 6, orbit marking under all vertex permutations covers each labelled edge mask. After excluding isolates there are 156 representatives of 28,264 labelled graphs. Direct subset enumeration with perfect matching recursion yields 10,619 labelled equality cases and 17,645 strict cases. Breadth-first search on sets covered by edge endpoints checks the edge–vertex identity separately.
- The program tries all 1,356 choices of roots and probe representatives on these representatives. It enumerates interior partitions, red labels via tree search, blue Hall subfamilies and tight barriers. The least obstruction size agrees for ordinary witnesses and for witnesses robust under all choices of owners. Obstruction existence is compared with γpr < 2|D| and the existential conclusion with γpr = 2γ.
- Separate checks include the three-vertex path, cycles of orders 4–6, disconnected graphs, four decorated examples and the 13-vertex barrier graph at A = {a,b}. Across the main enumeration, decorations and barrier test, 12,741 partitions with a colouring reach a Hall rejection and 1,001 a barrier rejection. Two surviving configurations have nonempty red shadow. These are search counts, not counts of graphs.
- Strict expansion is compared with tree selection on all multisets of n−1 nonempty subsets of an n-element set for n = 1 through 5. The totals are 1, 3, 28, 680 and 46,376; the positive counts are 1, 1, 7, 188 and 16,626.

These finite checks cannot prove the universal characterization, certify its originality or replace the written proof.
