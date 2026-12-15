# Audit notes: the first class in optimal greedy packing colourings

## Source and scope

The numbered question is [Gözüpek–Peterin, arXiv:2409.00697v2, p. 14](https://arxiv.org/pdf/2409.00697v2#page=14), Problem 6.5. The definition of $i(G)$ is on p. 3 and Algorithm 1 and the Grundy maximization convention are on p. 4. A minimum independent dominating set is a *smallest maximal* independent set, not a largest independent set or a minimum unrestricted dominating set.

* All graph distances in a greedy run are measured in the original graph. Taking induced subgraphs in the independent-domination recurrence does not change the metric used for packing.
* The quantifier ranges over **all** optimal greedy orders. One tied optimum with a minimum first class suffices to exclude a graph. The manuscript also treats the different, non-greedy reading of the question: a feasible packing assignment using the right number of colours need not be an Algorithm 1 output. In that reading the class is empty.
* Theorem 1 is a graph-dependent structural criterion, not a fixed list of forbidden induced subgraphs or a claim of polynomial recognition. The two-sided induced universality argument rules out a forbidden-induced-subgraph description even relative to diameter three.

## Prior results and credit

[Theorem 5.3](https://arxiv.org/pdf/2409.00697v2#page=11) already describes the optimum by minimizing the sum of the first two class sizes over maximal independent sets and residual maximal cliques. The proof here uses its underlying first-fit mechanism directly. The additional step is to describe compatible first classes by neighbourhood supports, with independent deletion obstructions providing a threshold test. The separate row family exhibits unbounded forced excess.

The [companion result on Problem 6.4](../gozupek-grundy-64/README.md) gives non-diametrical exceptions to a numerical equality, not examples of the universal first-class obstruction. Its optimal order starts with the three centres, a minimum independent dominating set; the 15-vertex instance is reproduced as a negative control here. Neither the original formula nor that example is credited as this characterization. The construction, proof development and finite checks were AI-assisted. No claim of first discovery is made.

## Independent review and failure modes

An earlier independent mathematical review of the argument checked the representative-neighbour requirement, strict endpoints in the threshold, preservation of ties, and both branches of the row analysis. This historical review is not formal verification of the current files. The following are reproducible checks of points where changing a convention would change the result.

1. Supports must **contain** an obstruction to be blocked. Prune by inclusion at a fixed number of centres only. The checker constructs minimal forbidden sets and compares actual containment, direct excess, and the compressed computation.
2. Forbidden vertices in the recurrence are still domination obligations. The empty minimum is infinite. For each small graph, every pair of an induced vertex subset and a forbidden subset of it is compared with direct independent domination by subsets.
3. The row count in Theorem 3 matters. With two disjoint edges on four columns but only three rows, the optimum has pairs $(3,2)$ and $(4,1)$. Dropping the size assumption and using the strict inequality alone would give a false positive.

## Exact finite evidence

Run `python3 -B verify.py` without optimization. No external data or packages are needed.

* The program enumerates all edge sets through six vertices that can have diameter three, skipping isomorphic copies by relabelling. For 49 representatives it replays every order (31,584 in total). For each possible second set it compares the **entire family** of first sets with the extension criterion. Controls include an edge in the shadow, a nonempty forced shadow, impossible transversals, adjacent choices, strict support inclusions and tied optima.
* For the larger examples it enumerates the first two compatible blocking sets from the distance matrix and replays their block orders. Any greedy order may be sorted by colour since all lower-colour witnesses remain earlier and equal colours cannot conflict. Above two all colours are singletons, so one suffix per pair suffices. This is not enumeration of all permutations of the 30-vertex example.
* Four in-range row examples include the unique optimal size pair $(7,1)$ at order 30, the tie $(5,2),(6,1)$ at order 20, the singleton-column case and a first row with a universal vertex. Two further controls use the too-few-rows example and the companion 15-vertex graph with an optimum $(3,2)$.

The general result rests on the written proof. The script neither establishes it by extrapolation nor certifies novelty.
