# An exterior barrier for the unit square shorter than three

**Written result with exact Python checks; not Lean-formalized.** Four segments of total length `5/2 + 1/√5 < 3` block every full straight line meeting the closed unit square, without entering its interior. This disproves [Dumitrescu and Jiang's Conjecture 2](https://arxiv.org/pdf/1311.3323v1#page=20). It does not determine the shortest exterior barrier or the optimum in any other class.

The barrier has two components: the path `(1,0) → (0,0) → (0,1) → (2/5,6/5)` and the segment from `(1/2,1)` to `(1,1)`. The latter's left endpoint lies on the straight chord between the **endpoints** of the path. Project onto any line: both components project to intervals, and those intervals therefore touch or overlap. Together they cover the projections of all four corners and hence of the square.

- [Illustrated proof](paper.tex) and [source, scope and audit notes](AUDIT.md).
- Run `python3 -I -B verify.py` from this directory. The [checker](verify.py) exhausts the direction and offset strata for these exact segments, checks their exterior placement and lengths, and exhibits a missed line after each single-segment deletion. No numerical angle sampling or optimizer is used.
