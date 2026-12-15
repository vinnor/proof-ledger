# Audit notes: Bence-Muk Question 6.2

## Statement and prior work

- [Bence-Muk, arXiv:2612.17085v1](https://arxiv.org/pdf/2612.17085v1), §2, Lemma 4.1 and Question 6.2 (pp. 3, 4 and 7), uses zero-based increasing tuples. The paper reports tightness through rank seven. Its constant vector on p. 6 concerns (S) and (M) alone. Our vector also satisfies (T) and **every** (P) row, not just a chosen subset.
- [Hughes, edition 6](https://mathdiscoveries.org/static/papers/erdos-matching-conjecture-s2/2026-12-13-v6/erdos-matching-conjecture-s2-2026-12-13-v6-paper.pdf), Definition 16 and Theorems 13–14, gives two related barrier weights. The source reports pair violations at selected ranks. The comparison in [the manuscript](paper.tex) supplies one common type of violating row throughout the stated ranges, translating to Hughes’s one-based indexing for that comparison only.
- [The Omega Institute, issue 43617 and comments](https://github.com/the-omega-institute/trureturing/issues/43617), 12 December 2026, reports restricted and dual computations at rank eight. We do not rely on these bounds or settle that rank.
- [Bence-Muk, arXiv:2612.18564v1](https://arxiv.org/pdf/2612.18564v1), treats actual families for large ranks and, in Corollary 1.6, biased measure under a restriction on the fractional matching number of a family. Neither is the objective with fractional edge coordinates studied here.

Searches by author, source identifier and pair-inequality terminology did not identify a previous answer in the material inspected. Indexing of recent preprints can lag. This is not an assertion of priority.

## Independent mathematical review

An earlier independent review of the argument checked the prefix direction in (S), the threshold count, the strict tests in (P), the fourth moment, covariance decay and the transfer from independent sampling. It also enumerated actual disjoint witnesses at small ranks and tested the failure of a one-sided construction. These are checks of the mathematics, not formal certification.

The distinction between two choices of scale count matters. For the finite gap, $m=200000$ is fixed, $T=4^m$ and $r\ge T^3$. For the limit, $m$ is instead the largest integer with $4^{3m}\le r$, so the error $19200/m+1/(6T)$ vanishes. The upper bound averages over disjoint triples, not independent edges.

## Python coverage

[verify.py](verify.py) uses integers and rational numbers. It checks fourth moments by exact binomial summation at lengths 4, 16 and 64, the margins after squaring, the geometric sum, the probability bound and the gap arithmetic, including the transfer inequality at the threshold rank. The written proof handles all larger ranks.

For local feasibility the script tests the first geometric scale and, separately, all square prefix lengths up to $n$. These grids test the row argument **without** the size hypothesis used only for density. Each edge is checked for the box and threshold conditions, and every comparable pair for (S). For every ordered disjoint triple $(a,b,c)$ it checks (M) and records every $e$ dominating both $a$ and $b$ via bit sets. For each $c$ the resulting union agrees with the canonical test of Lemma 4.2. Every witnessed ordered pair $(e,c)$ is tested, including $e=c$.

| Rank | Ordered disjoint triples | Ordered pair rows | Diagonal rows |
|---|---:|---:|---:|
| 2 | 630 | 196 | 7 |
| 3 | 16,800 | 4,950 | 30 |
| 4 | 450,450 | 143,143 | 143 |

The strict-boundary controls reject equality at either cutoff. For the negative control, let $r=7$, $n=22$, $c=\{4,\ldots,10\}$ and $e=\{1,3,12,14,16,18,20\}$. This is a genuine pair row: take the alternating split of the first fourteen points outside $c$, with $e$ the second part. At lengths 4 and 16 both pass the positive test, yielding an illegal sum $4/3$ if used alone. The negative-part test excludes $c$ and retains $e$.
