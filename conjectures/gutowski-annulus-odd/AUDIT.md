# Audit notes: unweighted Annulus Odd Crossing Number

## Scope and prior work

G. Gutowski, D. Jilg, I. Rutter and A. Wolff, [*Crossing Numbers in the Annulus Revisited*, arXiv:2612.05732v1](https://arxiv.org/pdf/2612.05732v1), pp. 2–3, Theorem 3 and Open Problems (p. 16). The source asks for hardness with all weights one. It prescribes both clockwise cyclic vertex orders and a nonnegative integer threshold. Every edge is simple, but the drawing need not be simple in the sense of forbidding repeated crossings or interior crossings of incident edges. The cost is an odd-pair count, not a crossing count, a count of pairs that cross at least once, or an independent-pair count.

[Pelsmajer–Schaefer–Štefankovič (2008), DOI 10.1007/s00454-008-9058-x](https://doi.org/10.1007/s00454-008-9058-x), [author-hosted journal PDF](https://www.cs.rochester.edu/~stefanko/Publications-new/J16.pdf), §4, p. 449, Eq. (11), already gives the fixed distinct-port odd-pair formula: the term for \(i<j\) tests \(x_i-x_j+[\pi_i>\pi_j]\) modulo two, then applies the two arc weights. Their adjacent same-order blocks of parallel unit copies implement integral weights (§3, p. 448, immediately before §4; also §5, p. 451). Neither the fixed-port calculation nor that unit-copy replacement supplies the present free shared-vertex port choices or an NP-hardness reduction with polynomially many distinct unit edges.

The weighted theorem of the source does not imply the result on unit edges. Our source problem is unweighted Simple Max Cut as in Garey, Johnson and Stockmeyer (1976). The construction uses individually labeled edges and polynomially many ports; group sizes abbreviate counts, not input weights. The hard subclass has every outer vertex of degree one. No matching-only, fixed-local-order or independent-pairs result follows.

## Proof obligations

- Splitting an endpoint into ports preserves every interior crossing parity. Cutting back stubs at their last exit from a crossing-free half-disc does not require original arcs to be radial or to cross a chosen neighbourhood boundary just once. The reverse disjoint fans preserve the same parities.
- With distinct ports the lift formula applies to all pair parities. Every choice of the per-edge bits and the port orders is realizable. Shared endpoints are reconstructed only after applying the distinct-port formula.
- The strict corner and controller field gaps exclude split or improperly signed background choices. The neutrality calculation includes both dummy blocks and all other rows.
- The local star lower bound holds for arbitrary anchor interleavings by representative sampling, not merely for block orders. Incoherence costs at least the scale parameter \(t\), exceeding the entire possible saving on inter-star signal pairs. Two explicit coherent orders attain the baseline inside the stars.
- The two signal tracks reverse their edge order but retain the within-edge inversion on both tracks. Only a shared input edge gives a noncancelling signed term. Each cut edge saves exactly two, so the threshold is integral and nonnegative.

## Exact finite checks

The standard-library checker counts translated intersections at rational split ports and compares winding parities; it checks background fields, 80,640 local representative orders with spin choices, 46 graphs without isolates and 692 coherent assignments. The unit-edge replay counts inversions directly at 80,686 distinct ports. Reversing one track's within-edge order deliberately destroys the cut saving in the negative control. These are finite controls, not a certification of the topology or a replacement for the all-input proof.
