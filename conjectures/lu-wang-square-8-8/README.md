# A counterexample to Lu–Wang Conjecture 8.8

**Written disproof with exact Python checks.** [Lu and Wang, arXiv:2612.15150v1, §8, Conjecture 8.8](https://arxiv.org/html/2612.15150v1#Thmconjecture8.8) ask whether, for every ε > 0 and all sufficiently large integers t, each K_{t,t}-minor-free graph G of sufficiently large maximum degree Δ (with the degree threshold allowed to depend on t and ε) satisfies χ(G²) ≤ (1 + ε)t^(2/3)Δ. Here G² joins distinct vertices at distance at most two in G.

For every integer t ≥ 8000 and every integer degree threshold D ≥ 1, we construct a finite simple K_{t,t}-minor-free graph G of maximum degree Δ ≥ D whose square contains a clique larger than (109/100)t^(2/3)Δ. In particular, ε = 9/100 disproves the conjecture. This is minor exclusion, not merely exclusion of a biclique subgraph, and it does not settle the K_t-minor-free Conjecture 8.6, planar Wegner colouring, or the optimal leading coefficient.

We use the graph family, simplicial completion and branch-set encoding from Lu–Wang Proposition 8.9 and Claim 5. The family extends the four-group example of [Havet, van den Heuvel, McDiarmid and Reed, §6](https://arxiv.org/pdf/0807.3233v2#page=30). The improvement comes from counting incoming wedges in an orientation of edge-disjoint rooted spanning trees of the branch graphs.

- [Proof and references](paper.tex)
- [Audit and reproduction notes](AUDIT.md)

Run `python3 -I -B verify.py` for the finite controls. These exact checks supplement the unbounded proof.
