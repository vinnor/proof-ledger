# Verification record: five star edge colors for generalized Petersen graphs

## Statement and attribution

[Zhu and Shao](https://doi.org/10.7151/dmgt.2195), *Discussiones Mathematicae Graph Theory* 41 (2021), 427–439, define the two-layer cubic graph on p. 428 and formulate the target on p. 438. The full range here is n ≥ 4, 1 ≤ k < n/2, with the usual finite simple graph and integer parameters. A star edge coloring is proper and excludes *both* bichromatic paths on four edges and bichromatic four-cycles. The conclusion is an upper bound of five, not exact equality for every graph. The excluded GP(3,1), the degenerate boundary n = 2k, and general subcubic graphs are outside the theorem.

## Prior-art boundaries

- Zhu and Shao's Theorem 2 characterizes index four (4 divides n and k is odd); their Lemma 6 covers coprime n even and k odd. Their Theorem 5 gives a broad gcd ≥ 3 result with an exception. Their Theorems 7 and 9 already include GP(n,1) for n ≥ 5 and GP(6m,2). The strip proof does not claim each special case as a new theorem.
- [Omoomi and Vahid Dastjerdi](https://arxiv.org/html/2410.15024v1), Theorems 1 and 2: all gcd ≥ 3 is covered by Theorem 1, and some gcd = 2 parameters by Theorem 2. With u the least positive integer satisfying uk ≡ 2 (mod n), those cases are n ≡ 0 (mod 6), or n ≡ 2 (mod 6) and u ≡ 2 (mod 3), or n ≡ 4 (mod 6) and u ≡ 1 (mod 3). The former theorem is cited and explicitly used, not independently reproved here.
- [Hou, Li and Wang](https://arxiv.org/abs/2010.14349), Theorem 4.1, give the exact index for GP(3m,m), m ≥ 2. This single family is distinct from the universal upper bound.
- The contribution presented here is the remaining uniform coverage, via a phase rectangle, short integer relations, strip pumping and finite pullbacks. Neither first discovery of an individual strip nor a new general subcubic coloring result is asserted.

## Independent breaker review of the mathematical argument

A separate mathematical review used the source definition and tested the construction independently of the witness generator and its checking routines.

1. For the 12 two-edge and 48 four-edge lifted walks, it enumerated forbidden floor patterns and eliminated the phase and the two slopes using exact linear inequalities with strict upper floor bounds. No prohibited pattern was feasible, including the boundary. The shorter interval check in this package uses an overestimate in the safe direction: two compatible opposite pairs would be necessary for a violation.
2. It checked the finite color words by inspecting components induced by each pair of colors, rather than by the walk enumerator used here. Degree, simplicity, properness and component lengths passed. The common-block argument justifies arbitrary repetition even when the core period is shorter than the checked prefix; a rotated ten-column seed remains valid alone but fails after a misaligned insertion.
3. It checked the torus line by primitivity, the rounding error using the unnormalized generator and the index reduction as a local bijection (not merely a vertex homomorphism). A lifted alternating path may close to a cycle downstairs, which is why forbidding both types of obstruction matters.
4. In the finite range it screened actual divisors independently of the gcd formula, and directly pulled back the six base colorings and checked all 31 residual graphs. First-certificate counts agreed: 116,410 cited-gcd, 364,742 rectangle, 7,417 strip quotient, 31 explicit quotient, zero uncovered.

## Exact certificate and its limits

Run `python3 -I -B verify.py`. The certificate embeds all four cores, 61 seeds and six further base words as triples of colors. It checks each seed range, each word, each long-seed prefix, and all admissible finite parameters. Negative controls include a proper coloring of the cube that alternates on its square, a misaligned seam, malformed palettes/length, zero and self-inverse generators, and an improper monochromatic word. Assertions must be enabled; optimized execution stops explicitly. The verification is a written proof with an exact finite certificate, not a proof checked by a formal kernel or a claim of journal peer review.
