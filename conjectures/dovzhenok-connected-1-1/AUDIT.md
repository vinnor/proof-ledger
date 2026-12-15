# Audit notes: Dovzhenok Problem 1(1)

## Statement and prior work

[Dovzhenok, arXiv:2612.05704v1](https://arxiv.org/pdf/2612.05704v1), §1 p. 2 and §4 p. 8, defines total coloring as assigning colors to vertices and edges with no properness restriction. Problem 1(1) asks for infinitely many pairwise non-isomorphic hosts of the same undirected type for every connected pattern of order at least three. The theorem constructs unbounded orders with no colors outside the pattern image. Copies are actual non-induced subgraphs, not maps or fixed-root copies. Restricting proof counts to prescribed pattern roles would not prove the statement.

Dovzhenok's Theorem 1 covers totally colored cliques. [Dovzhenok and Filuta](https://arxiv.org/abs/2609.19245) settle the uncolored connected question, and [Zhang](https://arxiv.org/abs/2611.10557) studies the uncolored regular-host spectrum. [The public disconnected refutation](https://www.trureturing.org/research/dovzhenok-2026-problem-1-2/) pertains to Problem 1(2), not item (1). We use none of these as proof dependencies. Bounded author, source and subject searches did not identify another resolution of the connected totally colored question. This does not establish priority.

## Mathematical review points

An earlier independent mathematical review checked the following parts of the argument:

- Counting injective edge-preserving maps rescales the vertex counts by the same colored automorphism number, because the image includes the mapped edge set. Counts containing both test vertices cancel in their score difference. Extra edges do not invalidate non-induced images.
- In the fine switches, adjacent rows complement each column to half occupancy, including saturated columns. The incident edge being compared is marked. Pair permutations move only ordinary vertices within one type, and the coarse changes occur in at most one adjacent row pair at a fixed threshold. A row signal dominates the nuisance edits, including the two holes introduced by comparing ordinary twins. If an edit would force four mapped vertices in a three-vertex pattern it contributes zero.
- The generic-polynomial argument rules out equality of two ordinary derivatives by finding a monomial whose mass replacement would have too few distinct feasible image-edge pairs. The forbidden-edge union bound tolerates one prescribed ordinary subtype; the witness path need not be induced. All margins are fixed before the size limit.
- The star case treats the special center role and uses an auxiliary exceptional chain. In the monochromatic case both center orientations may contribute; the proof compares both. The forward gain and reverse error use fixed positive margins before letting the host scale grow.

## Exact checks

[verify.py](verify.py) checks 42 connected labeled graphs of orders three and four, 348 oriented two-edge paths (174 with a chord), and seven pathless start roles. It also checks cyclic forbidden-width monomial witnesses, paired-column threshold counts and sign imbalance. Removing the odd-row reflection or balancing the positive and negative groups exactly gives negative controls. Thirty colored star tests compare centered and reverse-centered formulas with direct image enumeration.

An additional test exhausts both colors on every vertex and edge of eight connected patterns. On their two-vertex-per-role blowups, the program compares direct injective maps, distinct image edge sets multiplied by the colored automorphism count, and a formula summing over all color-preserving role maps. The 2,400 colorings include 376 with a mixed-role map and 42,032 distinct images summed across test cases. The image-edge convention is justified because every vertex in these patterns is incident to an edge. A triangle and a four-cycle check non-induced copies and center reversal explicitly.

These are finite tests of the proof's ingredients. They do not certify arbitrary host orders or the asymptotic error bounds.
