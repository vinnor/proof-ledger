# Source and verification notes

## Scope and prior work

Yamaan Attwa, [*Ramsey Non-equivalence of Trees*, arXiv:2612.20314v1](https://arxiv.org/abs/2612.20314v1), defines the two-color arrow relation on [p. 1](https://arxiv.org/pdf/2612.20314v1#page=1) and poses [Question 20 in §4, p. 7](https://arxiv.org/pdf/2612.20314v1#page=7). These are edge colorings of the ordinary Cartesian product, not vertex colorings or a strong product. A copy need only preserve edges. No labeling, orientation, inducedness or coordinate restriction is imposed on it.

Attwa's Theorem 3 uses a different host. The coordinate coloring discussed just before Question 20 avoids *other* nonisomorphic trees of at least the given order, but retains copies of the target in one coordinate. The construction here changes colors both within rows and along columns to avoid the target itself. This is one counterexample to the universal assertion for trees of order at least four. It does not dispute Theorem 3, decide Question 19 about connected graphs, classify all such trees, or assert minimality or priority.

## Independent structural audit

- The 45 columns carry 45 tree edges apiece, and the 46 rows each carry 990 clique edges. The 25 leaf rows, five designated 36-cliques, and 20 core edges per column contribute respectively 24,750, 3,150 and 900 red edges. This leaves 18,765 blue edges.
- In blue, a large enough connected component has one hub row and 225 pendants. All 21 non-leaves of a copy must lie in that row. A cover of nine vertices there cannot meet the ten disjoint edges of the core matching.
- In red, discard components too small for the tree *before* restricting the hubs by degree. Isolated leaf rows have high degree but only 45 vertices. In the remaining component a radius-four ball meeting multiple designated cliques has fewer than five eligible vertices in total, even if several come from one clique. For a single clique, neither a detour through another clique nor a simple excursion within a column can fit a hub-to-hub path. The core and at least 20 leaves would then require 41 positions, not 36.
- A separate finite cross-check of the construction enumerated possible center vertices in the large red component using non-backtracking walks of length four to degree-six-or-higher vertices. Of 945 centers, 720 fail the center degree requirement and 45 have just four possible endpoints. For each of the remaining 180, the union of supported walks has 36 vertices; even the five largest external leaf allowances together add only five. This alternative check is not needed for the written proof.

## What the supplied checker does

The [standard-library script](verify.py) uses zero-based arms and columns. It verifies tree connectivity and size, hub paths and matching, the Cartesian neighbor set at every vertex, and the two color classes. It tests blue covers and red radius-four balls, interclique distances, single-clique return obstructions and capacity. It checks every one of the 45 target edges and injectivity for an explicit red copy after moving an omission from column 44 to column 0 in the last hub row. The changed coloring must fail specifically at the mixed-clique test. Optimized mode is rejected so that assertions cannot silently disappear.

These finite tests are not an exhaustive search over all tree embeddings. The [paper](paper.tex) explains why the obstructions exhaust the possible placements. The counterexample, argument and computations were developed with AI assistance (GPT-6.3 Astra High); no formal verification is claimed.
