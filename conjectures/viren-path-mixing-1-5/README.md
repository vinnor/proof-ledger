# Uniform average mixing on paths: Viren's Conjecture 1.5

**Written result with exact Python checks.** For every integer q ≥ 3, the adjacency quantum walk on the path with q−1 vertices admits uniform average mixing under a Borel probability law on real observation times if and only if there is no parity collision. A collision means equal positive eigenvalue differences with opposite index-gap parity. The law may have finite support. This is not instantaneous mixing or a claim about a uniform time average.

- [Written proof](paper.tex)
- [Verification and scope](AUDIT.md)
- [Original question, arXiv:2612.12347v2](https://arxiv.org/pdf/2612.12347v2#page=3)

Run `python3 -I -B -S verify.py` with Python 3.12 or newer. The checker verifies the finite coefficient inequalities and relation tables used in the proof; it is not a formalization.

For reproducible TeX output on the same installation, set `SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 TZ=UTC` and run pdfLaTeX with `-no-shell-escape -interaction=nonstopmode -halt-on-error` twice in a clean directory.
