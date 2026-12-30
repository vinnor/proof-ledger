# A missing rank size in ordinary differential posets

**Written, computer-assisted proof with exact Python verification; not Lean-formalized.** In an ordinary 1-differential poset, the sizes of all ranks except one can be held fixed while the possible sizes at the remaining rank skip an integer. This answers [Stanley and Zanello, Question 4.5 (2011 preprint)](https://arxiv.org/pdf/1111.4371v1), published as [Question 18 (2012), p. 15](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i2p13/pdf), in the negative.

The ranks through 16 have sizes **1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231**. Rank 17 can have **297** or **299** elements, but it cannot have **298**, no matter how the preceding elements cover each other. Both witnesses have sizes 528 and 825 at ranks 18 and 19, then the same infinite tail obtained by adding the previous two sizes.

The [paper](paper.tex) proves why the finite search is exhaustive and why the tails agree forever. It uses Wagner's reflection extension; the earlier Stanley–Zanello counterexample for parameter 4 does not settle the question for parameter 1. The missing integral midpoint also refutes [Byrnes, Conjecture 5.10, p. 42](https://www-users.cse.umn.edu/~reiner/ByrnesThesis.pdf), as a consequence of the same example. No assertion of minimum rank or classification of other gaps is made.

Run `python3 -I -B verify.py` with standard-library Python 3.10 or later. The [checker](verify.py) enumerates every compatible incidence history with these numerical sizes, checks all emitted layers, and builds the two endpoints through rank 19. It does not enumerate an infinite poset; that part is the reflection argument. See the [audit notes](AUDIT.md) for the controls and independent finite cross-check.
