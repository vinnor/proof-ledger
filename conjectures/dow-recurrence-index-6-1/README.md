# Counting double occurrence words of index two

**Conjecture 6.1** in [Cohen-Rider, Riehl and Wang Hu, *Pattern Recurrence Indices of Double Occurrence Words*](https://arxiv.org/abs/2612.00880v1).

A double occurrence word contains each of its symbols twice. Label the symbols in order of first appearance. A reduction removes two disjoint copies of a contiguous block, allowing the second copy to appear in reverse. The index is the fewest reductions needed to empty the word.

For every $n \ge 3$, the number of words on $n$ symbols with index exactly two is

$$
a_{n,2} = \frac{7n^3-18n^2-7n+30}{3}.
$$

For example, deleting both copies of `34` in `12234341` leaves `1221`. Deleting `12` and its reversal finishes the reduction. The original halves are neither equal nor reversals, so one step cannot suffice.

| Symbols | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Words of index two | 12 | 54 | 140 | 284 | 500 | 802 | 1,204 |

## Proof

A canonical decomposition groups paired adjacencies into at most four components. Classifying the resulting signed skeletons and counting their admissible lengths counts each word once, even when several reductions work.

[Read the paper](paper.tex) · [Statement](Spec.lean) · [Lean proof](Proof.lean) · [Exact checker](verify.py) · [Verification](AUDIT.md)
