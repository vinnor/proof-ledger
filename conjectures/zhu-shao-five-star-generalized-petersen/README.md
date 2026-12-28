# Five star edge colors for generalized Petersen graphs

For every integer (n ≥ 4) and (1 ≤ k < n/2), the generalized Petersen graph GP(n,k) admits a proper edge coloring with at most five colors in which no path or cycle of four edges is bichromatic. Here (n) is the number of indices in each layer; the graph has (2n) vertices. The result answers the [closing conjecture of Enqiang Zhu and Zehui Shao, p. 438](https://bibliotekanauki.pl/articles/32083878.pdf#page=12). It does not assert that five colors are necessary for every pair, cover GP(3,1), or address arbitrary subcubic graphs.

**Proof.** [The paper](paper.tex) applies [Omoomi and Vahid Dastjerdi, Theorem 1](https://arxiv.org/html/2410.15024v1), for gcd(n,k) ≥ 3. In the remaining range a phase rotation colors both layers unless a short arithmetic relation gives a covering onto a certified narrow strip. A common prefix of each cyclic coloring and its core controls both seams for arbitrarily many insertions. Six further explicit base colorings finish the bounded parameter range.

**Reproduction.** Run `python3 -I -B verify.py` (Python 3.10 or later; standard library only). No downloads, external solver, floating point, or random choices are required. The checker validates the entire phase rectangle, four periodic cores, 61 seeds, six exceptional quotients, and the exhaustive split of all 488,600 admissible pairs with (n<1400). It rejects optimized execution. The all-orders reduction and covering argument are written mathematics; the checker does not replace them with testing a long prefix.

See [the audit record](AUDIT.md) for independent checks and limits of the claim.
