# Audit: critical exponent of the general Trinajstić index

## Statement and source

The object is equation (2) in [Pacheco, Ponciano and Dantas, arXiv:2612.29822v1](https://arxiv.org/pdf/2612.29822v1). Its summation is over **every** two-element vertex set of a finite simple tree; the two strict proximity counts exclude ties. Dividing by (n−2)^α leaves comparisons at fixed n,α unchanged. Theorem 14 distinguishes the three regimes below, at and above the unique crossing. This result answers the growth question on p. 19, not the adjacent questions on finite values and extremizing trees.

## Independent mathematical review

A separate mathematical reviewer checked the underlying proof against the original paper, including these potentially decisive points:

* Removing the middle edge of an odd path gives the two strict proximity classes. At an even midpoint, all components other than the two endpoint-directed branches belong to the tie set. This gives both the edge weights and the grandparent weights used in the short case.
* At either centroid, the component above a nonroot vertex can have size exactly n/2. The edge-deficit inequality remains valid then, including for nonintegral real exponents ≥1. Counting proper nonroot ancestors gives the edge-loss bound. In the short case the grandparent pairs are distinct from the edges and from each other; their guaranteed surplus is at least 2^(−α)m/2, positive because a non-star has a vertex of depth at least two.
* On a diameter path the signed middle-edge imbalances increase by at least two. The integer-rounding allowance leaves ≥D/4 good central edges for D≥16, each supporting ≥D/4 distinct pairs. For fixed ε the complementary diameter regime eventually has D≥16; the order cutoff does not depend on the tree. The term (2ε−ε²)log₂ n dominates the logarithmic error.
* The earlier upper bound uses equal leaf counts at the ends of a path. Choosing the path length with the correct parity covers odd and even orders. It bounds the same normalized quantity from the opposite side of the crossing.

The independent review also used a separate implementation, not distributed as `verify.py`: 5,912 recursively labelled trees of orders 3–8 (158,322 pair instances and 7,992 centroid choices), 4,400 decorated diameter paths (421,628 good odd pairs), and 66 balanced double brooms. A bicentroid example of order 8,192 tested the short case at exponents 3/2, 5/2 and 7/2 by exact comparisons. These totals are from that review, not extra checks performed by the packaged routine.

## Packaged exact diagnostics

`python3 -I -B verify.py` generates unlabeled trees by adding leaves and removing isomorphic duplicates with centroid-rooted canonical forms. It tests all 434 shapes of orders 3–11, computing strict distances on 20,397 pairs and checking 493 centroid choices. For 40 longer paths and decorated paths it directly checks 7,410 odd pairs against their middle-edge components. A non-star of order 2,049 exercises the actual short-diameter cutoff. Negative controls on the four-vertex path reject edge-only sufficiency, universal positive middle-edge imbalance and star minimality at exponent two for all orders. All comparisons are integer-exact. None of these finite checks establishes the asymptotic theorem.

## Prior art and attribution

Pacheco, Ponciano and Dantas use centroid decompositions, give the midpoint description (Lemma 3), positive-exponent crossing criterion, fixed-exponent estimates and balanced-double-broom upper limsup; their construction and upper coefficient are not contributions of this result. Their p. 19 separates the question of asymptotic growth from exact values and classification. Kramer and Rautenbach, [*Minimum distance-unbalancedness of trees*](https://doi.org/10.1007/s10910-021-01228-4), J. Math. Chem. 59 (2021), 942–950, used pairs at distances one and two in their lower-bound method (Theorem 1 and Lemma 2), and established the extremal inequality at the single exponent one. Wang, Lin and Zhang, [*General Trinajstić index*](https://doi.org/10.5562/cca3920), Croat. Chem. Acta 95 (2022), 93–99, introduced the parameterized index and had already obtained an explicit double-broom formula. A preliminary literature screen found no earlier matching uniform lower bound: the source’s standard and expanded OpenAlex citation lists and its DataCite forward count were empty in that snapshot; Semantic Scholar was unavailable, not counted as zero. The new claim is the matching liminf uniformly over all trees as order increases. No independence of the upper bound from these authors, absolute priority guarantee, formal verification or journal peer-review status is asserted.
