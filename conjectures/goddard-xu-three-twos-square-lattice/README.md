# Three twos in a packing coloring of the square lattice

**Written proof with exact Python checks; not Lean-formalized.** For the sequence (2, 2, 2, 3, 4, 5, …), the entire infinite square lattice admits a packing coloring with 96 colors. Distinct vertices of color 1, 2 or 3 are at least three grid steps apart; for color *i* ≥ 4 they are at least *i* steps apart. This proves finiteness, not that 96 is best.

The construction answers the three-twos question of [Goddard and Xu, after Proposition 8](https://people.computing.clemson.edu/~goddard/papers/latticeColorings/latticesFinal.pdf#page=9), one case of [Brešar et al., Problem 16(i)](https://users.fmf.uni-lj.si/klavzar/preprints/DMGT-2320.pdf#page=43). It partitions the plane by refining five lattice cosets. On one branch the later labels fit into a binary tree; a separate five-way split reserves the otherwise awkward labels 17 through 20.

- [Proof, construction table and sources](paper.tex) · [Scope, prior work and independent checks](AUDIT.md)
- Run `python3 -I -B verify.py` (standard library). The [checker](verify.py) enumerates all 25,600 sites of a 160 × 160 period, checks coverage and all 96 exact minimum distances, and tests deliberate errors including conflicts across the seams.
