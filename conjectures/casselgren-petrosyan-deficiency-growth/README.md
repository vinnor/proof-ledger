# Linear growth of degree-extremal weak local interval edge-coloring deficiency

**Written proof with Python checks.** For every integer $D\ge512$, the maxima $W(D)$ and $L(D)$ of weak and ordinary local deficiency over finite simple graphs of maximum degree exactly $D$ satisfy
$D/512\le W(D)\le L(D)\le D$.
This answers the maximum-degree question in [Casselgren–Petrosyan, Problem 6.1](https://arxiv.org/html/2609.15873v1#S6). Ordinary linear growth follows already from their work; the additional bound proved here is linear growth for the weak extremum.

The colorings are proper integer edge colorings, without cyclic wraparound. For each graph the weak and ordinary costs are minimized separately. No sharp constant, minimum example, classification by graph order, or result about triples of deficiencies is claimed.

- [Paper source](paper.tex) contains the proof and references.
- [Verification notes](AUDIT.md) describe the proof, prior work, and the scope of the finite checks.
- Run `python3 -B verify.py` from this directory. The standard-library checker uses exact arithmetic and no inputs or random sampling. The written proof establishes the unbounded result.
