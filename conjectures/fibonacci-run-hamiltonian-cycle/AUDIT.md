# Scope, prior art and audit

## Original question and result

[Ömer Eğecioğlu and Vesna Iršič, *Fibonacci-run graphs I: Basic properties*,
Discrete Applied Mathematics 295 (2021), 70–84](https://sites.cs.ucsb.edu/~omer/DOWNLOADABLE/Fibonacci-run_Graphs_I_21.pdf#page=12),
§9, p. 81, give the mod-three obstruction (Lemma 9.1) and list $R_1$ as
noncyclic in Table 1. The remaining positive claim is a simple Hamiltonian
cycle in $R_{3k+1}$ for every integer $k\ge1$. It concerns ordinary Hamming-one
adjacency on the words satisfying the strictly longer zero-run condition
after appending two zeros. There is no claim for $R_1$, of any new negative
residue-class result, or of a new Hamiltonian path theorem.

## Prior work and dependencies

- The source's Table 1 already gives cycles in dimensions 4, 7 and 10; Theorem
  9.2 handles Hamiltonian paths, not closure.
- [Jean-Luc Baril, Sergey Kirgizov and Vincent Vajnovszki, *Gray codes for
  Fibonacci $q$-decreasing words*, Theorem 3 and §4.2](https://arxiv.org/abs/2010.09505v2)
  provide the constrained one-bit path and its two endpoints used inside the
  blocks after reversal of the padded run words. The cyclic splicing argument
  here is not supplied by that theorem.
- The [cyclic two-bit Gray-listing result](https://doi.org/10.1007/978-981-97-0566-5_8)
  permits transitions outside the edges of $R_n$. The
  [cyclic two-bit result for Lucas words](https://doi.org/10.4230/LIPIcs.CPM.2025.22)
  concerns a different word family. Neither is the one-bit cycle statement
  proved in this package.

## Independent research audit and reproduction

An independent proof-and-certificate audit of the construction checked the
partition and admissible port pairs, the affine Hamming-distance argument,
and induction on the normalized cut state. Its separate reader tested the
twenty tables (7,931 splices), 40,578 edge/lift distances, and 64 malformed
certificate or cut-state controls. It also tested expanded blocks with one,
two and five extra strips per repeating table and compared direct
run-condition enumeration with recursive prefix generation on small lengths.
The construction and finite data come from the Proof Ledger research effort;
the paper is presented without a personal byline.

The published-format checker embeds the original numerical appendix as
76,994 literal ASCII bytes (including the final LF), with SHA-256
`4292b8ebce37ad3880c620734c323c26c02f2948e67ac21b444df0c0d9e2f97b`.
It requires the pinned byte count and digest before decoding. The four
recurring tables have cut widths 6, 10, 8 and 10. The standalone checker
tests table coverage, one-bit splice distances, admissible incidence pairs,
matching-state closure and rejection of missing, repeated or loop splices.
It also expands complete one-bit cycles at $n=4,7,10$ (8, 34 and 144
vertices). The command is `python3 -B verify.py`; optimized Python is
rejected because the certificate checks use assertions.

The bounded computations are exact checks of supplied data, not searches
for arbitrary-size witnesses. The unbounded result depends on the written
distance and connectivity lemmas and the cited path theorem. No Lean check is
claimed.
