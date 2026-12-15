# The sharp semidegree threshold for packing spanning strong digraphs

**Written result with exact finite controls.** For all integers `k >= 2` and `ell >= 0`, this gives an effective finite formula for the least nonnegative semidegree in [Zhou–Bang-Jensen–Gao, Problem 4.1](https://arxiv.org/html/2612.07611v1#S4). Digraphs are simple and loopless, digons are allowed, every nontrivial cut sends at least `k` arcs, and vertices have at most `ell` non-neighbours. The formula covers all orders by bounding the order of every obstruction.

This is an exact algorithm, not a closed-form simplification or a practical enumeration. It does not impose an arc budget or address Problem 4.2.

- [Written proof](paper.tex)
- [Scope, credits and verification](AUDIT.md)
- [Exact finite controls](verify.py)
