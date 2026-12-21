# A recursively doubled Steiner triple system with two strict color counts

**Written proof with exact Python checks.** The same 2,047-point Steiner triple system, built by repeated doubling from the single triple, admits colorings with **10 and 11 colors**, each using exactly two colors on every block. This disproves the proposed equality of the lower and upper chromatic numbers for every such system ([Gionfriddo–Voloshin, §9 Problem 2](https://arxiv.org/pdf/2612.30869v1#page=10)). It is not a counterexample to the general gap conjecture, a minimal-order result, or a determination of all feasible color counts.

[Manuscript](paper.tex) · [Verification and source notes](AUDIT.md) · [Integer checker](verify.py)

The ten colors are already present on the first 1,023 points. The new layer of 1,024 points is divided into six groups that reuse old colors. A six-by-six table gives the required group incidences for all 1,023 matchings. The paper proves that these incidences can be lifted to actual pairs; recoloring the whole new layer with one new color then gives the eleven-color witness without changing any block.

Run `python3 -B verify.py` with Python 3 (without optimization). It checks all compressed rounds, the allowed color patterns, and the exact totals for all six loops and fifteen pairs of groups, and rejects three damaged certificates. It does not enumerate all triples or replace the written lifting argument. No Lean verification is claimed.
