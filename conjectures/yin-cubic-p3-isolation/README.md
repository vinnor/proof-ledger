# Three-vertex-path isolation in cubic graphs

**Proved. Written proof with exact Python checks; no formal verification.**

Every finite simple undirected cubic graph $G$ on $n$ vertices has a set $S$ of at most $\lfloor n/4\rfloor$ vertices such that $G-N[S]$ has maximum degree at most one. The neighborhood is **closed**: remove the chosen vertices and all their neighbors. The forbidden $K_{1,2}=P_3$ is a subgraph, not necessarily induced, so a surviving triangle fails.

This is the all-cubic conjecture of [Yin, An and Wu](https://doi.org/10.1007/s40840-024-01672-w), as stated explicitly in [Büyükçolak and Yetgin, arXiv:2611.39474v1, Conjecture 3, p. 3](https://arxiv.org/pdf/2611.39474v1#page=3). It includes disconnected graphs and graphs with triangles. It is not a classification of equality, a vertex-deletion result, or a bound for ordinary isolation.

The [written proof](paper.tex) compresses the triangle obstructions in a maximum cut and applies Lam and Wei's total-domination bound to the resulting graph. Lifting the two sides gives two feasible sets with combined size at most $n/2$, so one has size at most $\lfloor n/4\rfloor$.

Run `python3 -B verify.py` (Python 3.12+, standard library, no arguments or optimization). The finite tests enumerate labelled cubic graphs of orders 4, 6 and 8 and check local reduction and compression patterns. See [audit and limitations](AUDIT.md). The tests are not premises of the proof.
