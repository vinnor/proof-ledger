# Unweighted odd crossing number in an annulus

**Written proof with exact Python checks.** The unweighted decision problem is NP-complete even on disjoint stars with each outer vertex a leaf. This answers the question in [Gutowski–Jilg–Rutter–Wolff, § Open Problems, p. 16](https://arxiv.org/pdf/2612.05732v1#page=16). Both clockwise cyclic vertex orders are prescribed. The cost counts all unordered pairs of edges with odd crossing parity, including incident pairs that cross in their interiors.

[Written proof (TeX)](paper.tex) · [Exact finite checks](verify.py) · [Audit notes](AUDIT.md)

Splitting a shared endpoint into consecutive ports leaves the local order as a free drawing choice. For each fixed distinct-port order, [Pelsmajer–Schaefer–Štefankovič (2008), §4, Eq. (11)](https://www.cs.rochester.edu/~stefanko/Publications-new/J16.pdf#page=8) express pair crossing parity using the two port orders and one winding-parity bit per edge. Their adjacent parallel unit copies for integral weights (§3, p. 448) do not guarantee polynomial size for binary weights. The reduction here constructs polynomially many distinct unit edges in stars whose free port-order choices encode a cut in an unweighted graph. It does not establish hardness for matchings, fixed local orders, or counting only independent edge pairs.

Run `python3 -B verify.py` for the finite checks. They test strip parity identities, the corner and controller fields, the local star choices, exact cut accounting on small graphs, a replay with distinct unit edges and a deliberately broken signal order. They do not prove the geometric or all-input reduction argument. This is not a Lean formalization.

For a reproducible PDF on the same TeX distribution:

    export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
    tectonic --untrusted paper.tex

Gutowski, Jilg, Rutter and Wolff posed the unweighted question and used the strip-lift framework. The reduction and exact checker were developed through an AI-assisted investigation (GPT-6.3 Astra High). No priority claim is made.
