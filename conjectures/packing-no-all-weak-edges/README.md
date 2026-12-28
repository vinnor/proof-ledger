# A graph in which every edge is weak

**Written result with exact Python checks; not Lean-formalized.** On the residues modulo 37, join two vertices if their difference is one of ±1, ±10, ±11. This connected 6-regular graph has packing chromatic number 26. Subdividing **any one** of its 111 edges once gives a graph with packing chromatic number 24. Since 24 < 26 − 1, every edge is weak.

The graph itself is known: it is the hexagonal mesh H₄, also denoted TL₃₇, in [Thomson and Zhou, Example 1](https://arxiv.org/pdf/1205.5877#page=8). Its symmetry is inherited; the result here is about its packing colors under single-edge subdivision.

This gives a positive answer to [Brešar, Ferme, Klavžar and Rall, Problem 9(ii)](https://users.fmf.uni-lj.si/klavzar/preprints/DMGT-2320.pdf#page=42), contrary to the nonexistence suggested by [Brešar, Klavžar, Rall and Wash after Theorem 2.3](https://arxiv.org/pdf/1608.05577#page=7). It does not concern subdividing all edges at once, subcubic graphs or Problem 9(i). No smallest-example claim is made.

- [Proof and explicit color classes](paper.tex) · [Sources and audit details](AUDIT.md)
- Run `python3 -I -B verify.py` (Python 3.10+, standard library). The [certificate](verify.py) computes exact shortest paths, exhausts all nontrivial single-color packing classes, and constructs complete colorings attaining the matching lower bounds. For each edge it checks an explicit isomorphism to the representative subdivision. Negative controls distinguish the required replacement from retaining the old edge.
