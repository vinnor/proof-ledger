# Closed-convex non-monotonicity with word size at most three

This answers [Liu, Open Problem 6.2](https://arxiv.org/pdf/2612.03391v1#page=8). A 13-label code with 39 words, including the empty word, has a compact convex realization in four dimensions. Every word has size at most three. The single added word `AC` is a proper face of `ACG`; it leaves the simplicial complex unchanged and destroys closed convex realizability in every finite dimension.

[Written proof](paper.tex) · [Exact finite checks](verify.py) · [Scope and audit notes](AUDIT.md)

Run `python3 -I -B -S verify.py` with Python 3.12 or newer. It checks both planar traces using rational vertical decomposition and verifies the finite separation, word-count, partner-path and negative controls. It does not prove the dimension-free obstruction. No claim about open convexity or minimality is made.

For a reproducible PDF on the same TeX distribution:

    export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
    tectonic --untrusted paper.tex
