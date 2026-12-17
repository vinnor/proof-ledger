# Scope, provenance and checks

## Prior work and source

- [Romero, arXiv:2612.20479v1](https://arxiv.org/pdf/2612.20479v1), §5 p. 5, poses the unnumbered implication for every uniform optimum. Definitions 1–2 and §4 fix the graph class, all-terminal criterion, common shock parameter and adjacent pairs. The exact-outcome expansion is Lemma 5, local existence Theorem 6, and the small-cyclomatic-number results Theorems 8 and 11. In particular the source already handles paths, cycles and theta graphs in their respective classes. The argument here treats every size and proves the stronger local necessity.
- [Boesch (1986)](https://doi.org/10.1002/jgt.3190100311) is the independent-edge precedent cited in Romero §5. That model does not count overlapping adjacent-pair shocks. Minimizing the number of possible shocks alone is not a comparison of the reliability polynomials.
- The underlying cycle powers and long-chord constructions are classical [Harary graphs](https://doi.org/10.1073/pnas.48.7.1142). Their connectivity is proved directly here. The additional matching edits, boundary estimates and cubic splice are used to bound the leading loss, not to claim a new maximum-connectivity theorem.

The initial screen (16 December 2026 UTC) checked the source and its versions, bibliographic and citation indexes including arXiv, DataCite, Crossref, OpenAlex and Semantic Scholar, and mathematical repositories including OpenAI Math and Solved Conjectures. No exact earlier adjacent-shock almost-regularity theorem was identified there. This is a bounded search, not a priority guarantee. Independent-edge or three-hop reliability results are not the same assertion.

## Independent breaker review of the underlying argument

An independent mathematical audit checked the source quantifiers and leading-term comparison, including the core-stripping bound, multiplicities of stars with repeated edges, mixed-edge estimates at odd floor, connectivity after the cubic splice and the strict degree-five correction. In particular, two cubic centers can isolate an edge rather than a vertex; omitting these pairs would invalidate the benchmark count.

The audit also enumerated minimal shock covers of edge cuts by a separate method. Represent a cut as an edge mask, choose one uncovered crossing edge, try every incident partner and remove both from the mask. Prune when more than twice the remaining shock budget is uncovered. At the first successful budget deduplicate unordered shock sets across cuts. Among 994 connected graph types of orders 3–7, all 76 leaders (including ties within each order and size) by failure order then count were almost regular. This was a check of the mathematical argument, not external peer review or a claim that the script below enumerates isomorphism types.

## Reproducible integer controls

Run `python3 -B verify.py` with no additional arguments. Optimized execution is rejected. No floating-point probabilities are sampled. The direct count lists unordered shock subsets, deletes their union and tests connectivity. The first positive count is compared with a prediction derived from degrees and mixed edges.

- At orders 3–42, construct a competitor for every feasible edge count (11,520 cases). Check size, connectivity, degrees, relevant cycle-power inclusions and mixed-edge bounds. For floor degree at least two, test all deletions of exactly the benchmark shock budget in vertices at orders up to 12, also through 24 at floor three (55,286 tests).
- Directly check 68 benchmark leading profiles: orders 3–9 for budgets at most two, plus orders through seven for budget three.
- Enumerate every connected labelled graph of orders 3–6. Of the 27,474 graphs, 24,329 are unbalanced. Relative to their benchmarks, 8,055 lose by earlier failure and 16,274 by more sets at equal failure order.
- In the triangular prism, disallowing overlaps gives 45 instead of 63 bad pairs; dropping the cubic-edge term predicts 54. In the complete graph on six vertices, forbidding overlaps gives 360 rather than 540 bad triples. Two diamonds joined by matching their degree-two vertices have 120 bad pairs versus the 84 counted by stars and cubic edges alone: the stronger connectivity hypothesis matters for exactness. An eight-vertex graph with degrees 3,3,3,3,3,4,4,5 gives 65 bad pairs, not the potential tie at 62 from the coarse lower bound.

These controls neither classify all maximizers nor replace the unrestricted written argument.
