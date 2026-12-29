# Verification record

## Scope and prior art

- [Donald E. Knuth, *Leaper graphs*, Theorem 7 and p. 20](https://arxiv.org/pdf/math/9411240#page=16). The area lower bound is Knuth's, not a consequence of the tile construction. The final question fixes height 2k+1; Knuth credits Bergholt for k=1, records the known exact value for k=2, and already notes the lower bound n≥36 for k=3. His Theorem 7 proof also uses a neighbor-capacity obstruction for leaper boards; the five-column sets in the present proof adapt that counting principle.
- [Nikolai Beluhov, *Leaper Tours*, §10, p. 29](https://arxiv.org/pdf/2104.13017#page=29) distinguishes the necessary width 4q+2 from the conjectured minimum 6q for (1,q) with even q≥4. The general large-board results do not give the minimum at this fixed height.
- [George Jelliss, *Leapers at Large*, giraffe section](https://www.mayhematics.com/t/pl.htm) describes T. R. Dawson's (2k+1)×4k tours (1928), including corner-to-corner paths; a spanning path is not required to close. The equality case of a capacity obstruction already appears in Jelliss's discussion of the 8×8 giraffe. The question here is about a single spanning circuit, not geometric symmetry, open paths or a collection of cycles. No claim of priority or external refereeing is made.

## Independent mathematical audit of the argument

An independent review of the underlying written proof checked both directions. The five-column neighborhood is in the *full* board, not just an induced strip: the selected cells cannot jump vertically by q. At k=3 all degree slots of the opposing set are filled, forcing a proper union of cycle components. For k=2, a proper 12-cycle is forced at widths 18, 20 and 22. These facts supplement, and do not replace, the original area bound.

The review reconstructed the prototype at physical coordinates, traced the six paths in each tile, and checked the distinct shift across the D-to-A seam. It checked that inserting a pair of C tiles has the identity port permutation, and that splitting the middle row preserves the upper and lower incidences and introduces no uncovered cells. The shift at the final seam is by one block, never a periodic edge of the board. This is a mathematical audit, not a proof-assistant replay.

## Reproducing the finite checks

`python3 -I -B verify.py` checks the four sets of six paired ends, their path lengths and cell coverage, the 24-port base cycle, the C port permutation squared, and the one-up/one-down incidences at every middle-row site. It generates the actual rectangle at q=4,6,8,10,12,20,50, checking every edge against the move rule, every degree, all cells, and global connectedness. The largest of these seven tours has 15,300 cells. Separately it checks all 399 even subthreshold widths between 4q+2 and 6q−2 for 2≤k≤20, replaying the three small forced 12-cycles without a Hamiltonian search.

Five negative controls reject a missing seam shift, a five-column test at the threshold itself, an odd expansion parameter, a tour with an edge removed, and a disconnected union of two degree-two cycles. A passing checker certifies the finite data specified here. The general conclusion uses the area theorem and the two uniform expansions in [the paper](paper.tex); finite tests alone do not prove it.
