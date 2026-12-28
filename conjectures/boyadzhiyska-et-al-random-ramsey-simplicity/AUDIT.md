# Scope and proof audit

## Source and prior work

The source is Simona Boyadzhiyska, Dennis Clemens, Shagnik Das and Pranshu Gupta, [*Ramsey simplicity of random graphs*](https://doi.org/10.1017/S0963548324000385), *Combinatorics, Probability and Computing* 34 (2025), 298–320. Question 6.2 in the journal has a big-Omega lower bound, not a little-omega bound. The proposed sequence has lower-scale ratio 1/10 and upper-scale ratio 1/(10√log n). It disproves the literal universal question. It does not settle the separate expectation immediately following that question, Question 6.3, a threshold, or behaviour throughout the interval.

The sufficiency direction and the well-behavedness input are due to those authors (journal Proposition 3.3 and Lemma 4.6). The proof of the first bound in their Theorem 5.1(c), §5.1, already gives parallel classes of cliques and sequential greedy component embedding by using the many isolates to ensure a sufficiently large remaining monochromatic clique by pigeonhole. Their bound requires a strictly smaller asymptotic scale; the extension here uses logarithmically small, possibly cyclic components and linearly many isolated vertices at a fixed positive coefficient. Neither the grid construction nor the packing method is claimed to be new. The [preprint](https://arxiv.org/abs/2109.04140) numbers the first two inputs differently.

The same question appears among the open problems in Pranshu Gupta, [*On extremal properties of minimal Ramsey graphs and cross intersecting families*](https://doi.org/10.15480/882.4979), chapter 3, Question 3.19 (p. 49), and Simona Boyadzhiyska, [*Minimal Ramsey graphs, orthogonal Latin squares, and hyperplane coverings*](https://doi.org/10.17169/refubium-41397), chapter 4, Question 2 (p. 89). Both use the same big-Omega and big-O scales. These sources and the journal motivate the fixed-coefficient counterexample; no wider range or general priority claim is made.

## Independent mathematical checks on the underlying argument

- Exposing a fixed vertex's incident edges leaves its specific neighbourhood's internal edges independent. Its being the minimum is *not* part of that conditioning. The estimates apply simultaneously by integration and a union bound before the minimum-degree vertex is chosen.
- A large connected component need not be a tree, but it contains a tree on exactly the required number of vertices by leaf deletion. At most twice the link edge count many vertices can be nonisolated. Both error probabilities remain negligible after multiplying by n.
- Every subset of d occupied cells has total row capacity d and total column capacity d. Reserving at least mL isolated vertices leaves room for the next component of order at most L in some single row (or column). The copy is not induced; the two colours need not use the same vertex labelling. Each colour degree is at most d−1. No claim of an exact threshold depends on the choice of 1/10.
- The target is isolate-free a.a.s. because the minimum-degree lower bound grows with n. The sufficient criterion requires more than uniqueness of the minimum. Its complete well-behavedness hypothesis follows from the published lemma because np/log n tends to infinity and p tends to zero.

## Computational scope

The checker lists nondecreasing row capacities and nontrivial-component sizes with isolate slack from the lemma, for 1 ≤ d ≤ 40. It checks first fit, requires the counts 385429 (all profiles) and 325390 (profiles with a nontrivial component), and exercises failing controls outside the slack hypothesis. Sorting represents profiles up to permutation; it does not test every order of allocations, every graph, or any asymptotic probability. The free-capacity invariant proves the result in every order and at unbounded sizes. These checks are not a substitute for the written proof or for independent review.
