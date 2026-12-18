# Minimum order of a claw-free subcubic packing obstruction

**Written proof with a Python certificate.** Apart from the triangle expansion $T(K_4)$, the least order of a finite simple connected claw-free subcubic graph with no $(1,1,3,3,4)$ packing coloring is **36**. This answers the first question in [Romaniello, §6](https://arxiv.org/pdf/2610.33803v1#page=12).

The result covers maximum degree **at most** three, not just cubic graphs. Distances are measured in the full graph and must be strictly greater than the radius of the color class. Repeated radii denote distinct classes; empty classes are permitted. The 36-vertex witness is already known. The lower bound covers all smaller graphs in the stated class beyond $T(K_4)$; it does not assert uniqueness or classify the minimum examples.

- [Paper source](paper.tex): proof of the graph reduction and the finite census, with the earlier upper bound and its credits.
- [Verification notes](AUDIT.md): certificate encoding, coverage, and prior work.
- Run `python3 -B verify.py` without arguments. The checker is self-contained, uses only the Python standard library, and replays the entire finite census. Run without Python optimization.
