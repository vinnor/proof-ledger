# Scope, prior art and verification

## Problem and prior work

[Attwa, Bishnoi, Fabian and Spiegel, *Maximum degree of Ramsey co-critical graphs*](https://arxiv.org/pdf/2612.23273v1) define co-criticality on pp. 1–2. The exponent and [Question 2 on p. 23](https://arxiv.org/pdf/2612.23273v1#page=23) concern two copies of the same cycle, not two vertex-disjoint cycles in one color. The prohibition is on ordinary subgraphs, not just induced copies. Each missing edge must destroy the existence of a good coloring, not merely prevent a fixed coloring from extending. The construction permits arbitrary recoloring.

The source's inequality (3) gives the diameter lower bound. Its Theorem 1.5 gives order $n^{1/3}$ for two four-cycles. Theorem 1.6 (p. 4), Definition 5.5 (p. 20) and Theorem 5.7, equation (15) (p. 21), already give a sublinear maximum-degree upper bound for every cycle length in Question 2: cycles longer than the triangle are nice. This bound does not yield the sharp exponent $1/(\ell-1)$. Theorem 1.6 also gives a bounded-degree result for tuples of trees of equal order. This package proves Question 2 for both odd and even $\ell\ge5$, not the general two-edge-connected graph question (Question 1) or the Singer difference-set question (Question 3).

[Siggers, *On highly Ramsey infinite graphs*, J. Graph Theory 59 (2008), 97–114](https://doi.org/10.1002/jgt.20324) supplies the sender input. The numbering used here is from the [author preprint, p. 2](https://graph.knu.ac.kr/preprints/On%20Highly%20Ramsey%20Infinite%20Graphs.pdf#page=2). Definition 2.1 and Lemma 2.2(a) apply to at least two colors and cycle lengths at least four. The main theorem's restriction to odd lengths at least seven is not a restriction in that lemma. We use only two colors: swapping them realizes either prescribed opposite assignment. The girth and separation properties are needed, not just a color constraint. We do not invoke Proposition 2.4 to glue a sender on vertices already in use.

## Independent audit points

- **Overlapping copies.** Count shared signals as sender edges. A short mixed cycle would have an old-only run between two terminals. A sender run with a nonsignal edge cannot pass between different signals; an alternate path around one signal leaves at most one closing edge, which would have to be shared.
- **Adaptive sampling.** Window independence is used for one fixed pair of positions and one window parity at a time. The centered trace expansion does not commute matrices. When estimating the walk counts, only the pure error product needs the spectral bound. The prefix tests are evaluated after each step; there is no conditioning on future survival.
- **Paths versus walks.** The distance test counts concatenated walks, which can revisit vertices. The start and the vertex a fixed number of steps from the end identify the excluded pair. The actual connecting path uses disjoint layers and avoids the designated center.
- **Quantifiers.** The global stop event is counted only once. For fixed $\ell$ the two failure exponents dominate the logarithm of the number of choices of the sets, center and parity. Every sufficiently large order is covered. This suffices for the infimum without an endpoint construction.

## Exact Python checks

`verify.py` uses no search files or randomness.

1. For $\ell=5,\ldots,9$ it tests each of 16 cross-edge patterns in a two-cycle model and a too-close auxiliary vertex at each length. The model tests separation only; it is not a sender.
2. It examines all graphs on six labeled vertices for two fixed disjoint pairs of vertices. There are 15,264 instances with a nonempty injection. A control confirms that a concatenation can fail to be simple.
3. At lengths five and six it compares the path test with cycle enumeration on all 33,792 single-color graphs of the corresponding order, including every choice of neighbors at the center. A four-vertex control illustrates the need to exclude that center from the path.
4. It checks parameter inequalities for $4\le k\le100$, not a symbolic proof for every $k$.
5. For each ordered-edge law on five vertices, it exhausts three independent draws and checks a centered sixth trace moment using integer arithmetic. These are small regression checks against values obtained by grouping words by index patterns. They do not certify the concentration bound at arbitrary order.

The proof is written, not machine-formalized. In particular the positive and negative controls do not certify the existence of the random construction or establish novelty.
