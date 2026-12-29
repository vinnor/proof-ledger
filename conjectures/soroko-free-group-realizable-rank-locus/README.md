# The realizable ranks of joins and intersections of free subgroups

**Written result with exact Python checks; not Lean-formalized.** For subgroups of prescribed ordinary ranks `2 ≤ h ≤ k` in any nonabelian free group, [the paper](paper.tex) proves that the possible pairs of join rank and intersection rank are exactly those described in [Ignat Soroko's Conjecture 1.3](https://arxiv.org/pdf/1901.04463v3#page=3). This concerns the intersection of the two given subgroups, not the sum over conjugates.

Write `v` for the join rank, `2 ≤ v ≤ h+k`, and `i=h+k−v`. All ordinary intersection ranks from zero through the following endpoint, and no others, occur:

| Join-rank deficit | Largest ordinary intersection rank |
|---|---|
| `i=0` | 0 |
| `1 ≤ i ≤ 2(h−1)` | `1+floor(i²/4)` |
| `2(h−1) < i ≤ h+k−2` | `1+(h−1)(i−h+1)` |

Soroko's Theorem 1.1 already constructs **all** the points listed. The contribution here is the matching upper bound: a compression-sensitive intersection estimate and a rank budget from the join, combining two theorems of Andrei Jaikin-Zapirain on [finite-index approximation](https://doi.org/10.1215/00127094-0000015X) and [subgroup rigidity](https://arxiv.org/abs/2403.09515v2).

Run `python3 -I -B verify.py` with Python 3.9 or newer. The [checker](verify.py) independently optimizes bounded rank budgets and computes concrete based-intersection and join ranks from word generators using folded graphs. These checks do not prove the analytic theorems or the unbounded statement. See the [audit notes](AUDIT.md) for their limits.
