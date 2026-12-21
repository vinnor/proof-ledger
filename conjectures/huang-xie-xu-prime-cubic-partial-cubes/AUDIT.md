# Verification notes

## Statement and proof obligations

The source is Huang, Xie and Xu, [arXiv:2612.29970v1](https://arxiv.org/pdf/2612.29970v1#page=15), printed p. 15, Problem 4.1. “Prime” means Cartesian-prime; “girth four” requires an actual square. The result is a nonunique generative description, not a finite list of graph types. No symmetry, planarity or fixed dimension is assumed.

* Each cross-pair has a socket word between its common projections. This supplies a Hamming-length path, without requiring a metric test after assembly. A cut of any isometric input gives back precisely such an interface: an axis constant on the sockets can vary on at most one shore.
* Slots are exactly three minus degree, including at the singleton. The terminal rule uses every slot and demands no left-shore square at a marked endpoint of a nontrivial path. This makes the endpoint lie on exactly one square after assembly.
* In the absence of any exposed corner, a connected cubic partial cube containing a square is a cube or an even prism: in the two-squares-per-vertex case the matching rungs flip a common bit around a cycle. A cycle component of the socket graph similarly saturates both shores, hence cannot occur in a prime target. Splitting at an exposed corner therefore recovers the required terminal join.
* The source's even-prism reduction, the general expansion characterization, cubic-inflation and arrangement examples, and the work on tribes and vertex-transitive graphs are antecedents, not claimed contributions. Potočnik–Vidali, [Theorem 4.2 and its proof](https://amc-journal.eu/index.php/amc/article/download/1684/1392#page=16), already classify connected cubic girth-regular graphs of girth four in the `(1,1,2)` signature case as prisms or Möbius ladders. No transitivity is required. The self-contained cube-coordinate argument rules out a twisted ladder and requires the prism cycle to be even; it is not a claim of a new girth-regular classification. The entire exposed-corner lemma is also a consequence of earlier results: connectivity and the absence of an exposed vertex propagate squares to every edge; [Cushing et al., Lemma 5.1(ii) and Theorem 5.2](https://arxiv.org/abs/1712.03033) give a prism or Möbius ladder in that triangle-free cubic case, and [Marc, Lemma 3.1](https://arxiv.org/abs/1509.04565) gives the even prism for these vertex-transitive partial cubes. The paper keeps a self-contained proof for use in the terminal construction.

## Independent mathematical review

An independent mathematical review checked both directions of the construction. It challenged the socket-face separation and the Hamming-length routes across a join, the partition of private coordinates in a cut, the slot counts that force cubicity, and the exposed-corner argument for primality and necessity of the marked linear-forest interface.

Separate finite tests compared 8,438 ordered pairs of subcubic isometric shores in the three-cube with nonempty overlap and spare slots at the overlap against all-pairs distances in the assembled graph. All 2,978 accepted and 5,460 rejected pairs agreed with that independent distance test. A separate 48-vertex signed-permutation example gave the expected 96 marked terminal joins after relabeling and padding; deleting one vertex made the terminal test reject. The test inputs and oracle calculations were independent of the packaged verifier; their results were compared against its interface and terminal routines. They are finite controls, not a proof for general order.

## Executable controls and limits

Run `python3 -I -B verify.py` (Python 3.10+). The assertions must be enabled. The script uses integer bit masks, exact Hamming distances and breadth-first graph distances.

1. Enumerate every nonempty socket subset in dimensions zero through three and every coloring of its maximal empty faces. Check shore intersection and the existence of a between-socket for 51,073 cross-pairs.
2. On every nonempty induced vertex subset of the cubes of dimensions zero through four, compare a fixed-coordinate recursive parser with an all-pairs distance and degree oracle. Acceptance counts are respectively 1, 3, 13, 131 and 3,240.
3. Test all four substitutions using two choices per shore at one open interface. A separate search finds two individually admissible shores with available slots and all socket axes varying whose joint empty-face conflict breaks isometry.
4. Accept the 24-vertex permutahedron and a 40-vertex arrangement example (48 and 64 marked terminal joins). The latter has 32 vertices on exactly one square and eight on none. Reject the square-free Desargues graph, the cube and prisms over cycles of lengths 6, 8, 10, 12 and 14 in the terminal test, while accepting their open-fragment parses.

The program does not enumerate arbitrary cubic graphs, prove completeness in unbounded dimension, or certify priority. Completeness and primality follow from the written argument, not extrapolation from small inputs.
