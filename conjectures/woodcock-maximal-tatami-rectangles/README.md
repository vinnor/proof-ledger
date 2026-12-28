# Counting maximal tatami coverings of rectangles

**Written result with exact Python checks; not Lean-formalized.** For integers `3 ≤ r ≤ c`, count the coverings of a fixed labelled `r × c` rectangle by monomers and dominoes in which no four tiles meet, restricting to coverings that contain the maximum possible number of monomers. The [manuscript](paper.tex) proves the proper-rectangle cases of Jennifer Woodcock's count and includes the previously known square case. Different placements are not identified by any symmetry.

Woodcock proposed the formula in 2010. It appears as Conjecture 3.14, equation (3.5), in [A. Erickson's 2013 thesis, printed pp. 29–30](https://dspace.library.uvic.ca/bitstream/handle/1828/4902/Erickson_Alejandro_PhD_2013.pdf?sequence=6#page=45). The extremal monomer count is inherited, as is the count on squares ([Erickson, Ruskey, Woodcock and Schurch, 2011](https://doi.org/10.37236/596)). Neither the original formulas nor these earlier results are new here.

The proof recovers the diagonal flips of a proper rectangle from signs on the two families of diagonals. One additional central orientation is possible for odd height and width one larger than height. Accounting for it gives, for example, **13** optimal placements on a 3 × 4 rectangle, rather than the 14 predicted by extending the neighboring parity formula.

**Reproduce:** run `python3 -I -B verify.py` with Python 3.9 or later and assertions enabled. The [checker](verify.py) compares literal small-board placements, transfer-matrix optima, explicit staircase flips, and exact arithmetic. Bounds, tail certificates and rejection controls are specified in the [verification record](AUDIT.md). These computations do not replace the proof for unrestricted height and width.
