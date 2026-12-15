# A sharp tangency bound for bi-infinite curves with disjoint pairs allowed

**Written proof with exact finite controls.** The maximum number of touching pairs is Θ(n log n) among n proper simple bi-infinite plane curves, with no triple point and at most one meeting per pair. This closes the gap following Theorem 6 of [Fuladi and Saghafian](https://arxiv.org/pdf/2612.12109v1#page=4). Pairs may be disjoint, and no monotonicity, direction of escape or sweep is required.

The new upper bound uses a first-touch lemma for chords of a disk and one binary split per charged pair. The lower order was already attained by x-monotone arrangements of [Ackerman and Keszegh](https://arxiv.org/pdf/2603.11885v1#page=12). This does not solve Pach's precisely-one-intersection conjecture for arbitrary finite arcs.

- [Written proof](paper.tex)
- [Sources and audit scope](AUDIT.md)
- [Exact finite controls](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12. The checks test finite endpoint allocations and wire events, not arbitrary topological embeddings.

For a reproducible PDF on the same TeX distribution:

    export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
    tectonic --untrusted paper.tex

## Contributions

Fuladi and Saghafian stated the extremal gap and supplied the disk model and earlier arbitrary-curve upper bound. Ackerman and Keszegh supplied the monotone first-touch method and the attaining lower order, with credit to Pach and Sharir for the earlier monotone order bound. The topological extension, binary allocation and written proof were prepared with AI assistance (GPT-6.3 Astra High). No priority claim is made.
