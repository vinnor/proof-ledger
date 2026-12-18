# A global obstruction for prescribed interval edge-coloring deficiencies

**Written proof with Python checks.** For every finite simple graph, the weak local interval edge-coloring deficiency $W$ is at most the ceiling of half the total deficiency $D$. Thus no graph has $(D,L,W)=(6,5,4)$, where $L$ is the ordinary local deficiency. This answers [Casselgren–Petrosyan, Problem 6.2](https://arxiv.org/html/2609.15873v1#S6) in the negative.

The result uses ordinary proper integer edge colorings, without cyclic wraparound. The three costs are minimized separately. The result does not classify realizable triples or answer the degree-extremal question in Problem 6.1.

- [Paper source](paper.tex) gives the full proof and attribution.
- [Verification notes](AUDIT.md) explain the finite checks and their limits.
- Run `python3 -B verify.py` with Python 3.12 or later. It checks the recoloring on all proper partial five-colorings of the labeled $K_4$, including positive exchanges and an improper single-edge recoloring control. The written proof, not this finite computation, proves the all-graph theorem.
