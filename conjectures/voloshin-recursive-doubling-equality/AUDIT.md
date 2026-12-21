# Scope and reproducibility

**Exact claim.** A Steiner triple system obtained by repeated doubling-plus-one from STS(3), of order 2¹¹−1, admits two strict bicolorings on exactly the same blocks. All ten (respectively eleven) color classes are nonempty. In each coloring, every block has exactly two distinct colors. The existence proof refutes a universal equality; it makes no claim about the least counterexample, the least feasible color count for this system, or a gap in a spectrum.

## Prior work and attribution

- [Gionfriddo–Voloshin, Definition 2 and §9 Problem 2](https://arxiv.org/pdf/2612.30869v1) fix the full recursive chain. Their Theorem 7 gives the amplification to long gap-free spectra once one counterexample exists. That amplification is not a new theorem here.
- [Gionfriddo’s survey, §4](https://doi.org/10.3390/math14010042) dates the recursively doubled equality conjecture to 2002 and distinguishes the general gap conjecture. [Buratti et al. (2001), Theorem 8 and §5](https://www.math.md/en/publications/csjm/issues/v9-n2/8294/) give small-order equality for all recursive chains with h<10 and equality for the projective systems. The final factorization here need not be the projective one.
- [Gionfriddo–Guardo–Milazzo (2013), Theorems 9–10](https://arxiv.org/abs/1106.1762) constructed extended bicolorings; their 127-point witnesses come from 63-point systems, not a full recursive chain starting with STS(3) (which would have equality at h=7). [Bujtás et al. (2017), Conjecture 1.2](https://doi.org/10.11650/tjm/8042) state the exact recursive question and study extension conditions and particular systems.
- [Omega issue 46273](https://github.com/the-omega-institute/trureturing/issues/46273) reports partial arithmetic and cut exclusions for the strict-largest-class case at exponent ten (order 1,023); the equal-half case is distinct. This is not a minimum-order proof for the present construction.
- The group-splitting lemma is a special case of [Bahmanian–Rodger, Theorem 3.1(A2),(A3),(A5)](https://arxiv.org/abs/1710.03836). The paper gives a Hall-matching proof of the special case; neither the general lemma nor the earlier doubling framework is claimed as original.

## Computational coverage and independent reconstruction

Run `python3 -B verify.py`. The checker handles integers only. It deals every row cyclically across its labeled rounds, checks per-round degree and allowed block colors, and totals all loop and cross-group multiplicities: 1,023 rounds, 523,776 final-layer pairs. It rejects (1) a sum-preserving change to the first table row that breaks pair balance, (2) two group-size changes that preserve the total but violate parity, and (3) a forbidden same-color loop in an active round. Optimization is refused so the assertions cannot be silently disabled.

A separate independent audit of the construction reconstructed the full system, checked the 698,027 triples against all 2,094,081 unordered pairs, and tested both strict colorings. This reconstruction is **not** what the packaged Python script executes. The paper’s detachment argument supplies the lift from its compressed certificate to an actual factorization. This is a written result, not a kernel-checked formalization.
