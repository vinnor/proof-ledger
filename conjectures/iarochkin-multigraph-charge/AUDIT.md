# Scope, prior art and audit

## Source and scope

Iarochkin, Mamleev, Shapko, Solganik and Yurov, *Bollobás–Scott bisections for maximum degree five*, [arXiv:2612.19394v1, Further questions, p. 39](https://arxiv.org/pdf/2612.19394v1#page=39), ask for the loopless multigraph version of [Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.19394v1#page=2). The paper starts with finite simple graphs. The companion preprint, *The Bollobás–Scott bisection conjecture for graphs of maximum degree five*, [Zenodo 25016724, v3, Question 8.9, p. 67](https://zenodo.org/api/records/25016724/files/Paper-II-preprint.pdf/content#page=67), explicitly counts both degrees and like-degrees with edge multiplicity. We use that convention: every edge contributes its full multiplicity to degree and to the internal or external count. Thus the internal count $L$ must satisfy $2L-d\le 1$, equivalently $L\le\lceil d/2\rceil$. Counting only distinct neighbours throughout would reduce to the simple support graph.

The answer covers every order and all intermediate charges of the prescribed parity, not just a balanced partition. Isolates and disconnected graphs are allowed. No result for loops, general colour-dependent capacities or Conjectures 9.4 and 9.5 is claimed.

## Prior art and contribution

- The source's Theorem 1.3 proves a stronger capacity statement **for simple graphs**. Both its [Appendix B, item 3, p. 41](https://arxiv.org/pdf/2612.19394v1#page=41) and [the earlier v3, Appendix A, item 6, p. 69](https://zenodo.org/api/records/25016724/files/Paper-II-preprint.pdf/content#page=69) report a census with no charge gaps for connected 4-regular loopless multigraphs on $3\le n\le10$ vertices. This computation covers a restricted class and is not a premise of the proof.
- [Section 3.2](https://arxiv.org/pdf/2612.19394v1#page=8) describes earlier descent arguments of Hao, Luo and Máčajová in the subcubic setting and the least-cost barrier of Mingchang Liu for bridgeless cubic graphs, both concerning capacity one. The reachable sides, least level, pivot analysis and charge-window method used here build directly on the question paper's §§3.3–3.6. We do not assume the simple-graph lemmas apply with edge multiplicity.
- The changes for multigraphs are to count bad vertices in the descent bounds, handle a blocked two-flip detour by isolating a parallel bundle and comparing both resulting count windows, and require the opposite-end sink conclusion only for a bad neighbour joined to the pivot by a single edge. No priority claim is made.

## Independent audit points

An independent examination of the underlying proof checked the following failure cases.

1. At odd degree a flip saving one edge need not be a descent. Only flips of bad vertices are used to propagate reachable sides downwards. Arbitrary cube walks propagate a common label only strictly below the least level.
2. A double flip may return to exactly the starting energy, as on two vertices joined by three edges. The proof includes equality in the blocked-detour case. A third bad vertex would need another heavy bundle outside the first, where at most one like incidence remains.
3. At the single-edge pivot the alternate flip need only be nonincreasing, not a descent. The proof uses a genuine descent in the other direction after the flip and treats even-degree ties. When one end is a sink and the opposite end has two bad vertices, the comparison is **with the sink**, not between all counts at the opposite end.

## Exact finite diagnostics

The standard-library checker generates multiplicities for unordered pairs in fixed order, bounded by both remaining degree budgets. Each labelled loopless instance has one such vector. The checker enumerates all sign masks and tests the opposite-side incidence condition. On the census it also checks nonemptiness, symmetry, parity intervals, descent inequalities and the bundle obstruction. The graph counts by order are 1, 1, 6, 69, 1,620 and 62,781. The code verifies these counts and the total number of signed inputs explicitly, even with Python optimization enabled.

Positive controls include a triple edge, doubled spokes, disjoint bundles and isolates. Outside the bound, the simple graph $K_{2,6}$ gives charges $\{-4,0,4\}$ as in [the five-author arXiv v1, Proposition 7.4 at $s=3$, p. 26](https://arxiv.org/pdf/2612.19394v1#page=26), and a three-leaf star with doubled spokes gives $\{-2,2\}$. The latter forces every leaf opposite the centre. Both have maximum degree six. These maximum-degree-six controls are outside the theorem's range and are not premises of its proof.

The checks supplement the written proof. They do not verify the full least-level argument or constitute an exhaustive proof across graph orders. The proof and checks were prepared with AI assistance (GPT-6.3 Astra High).
