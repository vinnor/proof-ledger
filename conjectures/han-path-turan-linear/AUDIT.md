# Scope, prior art and exact checks

## Source and contribution

[Han and Chen, arXiv:2612.24292v1](https://arxiv.org/abs/2612.24292v1)
specify vertex counts, non-induced subgraphs and reversal on
[p. 1](https://arxiv.org/pdf/2612.24292v1#page=1).
Their [Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.24292v1#page=2)
establishes the count and uniqueness for $n\ge c_r(\ell-1)^3$.
[Question 5.1, p. 11](https://arxiv.org/pdf/2612.24292v1#page=11)
asks for a linear bound on the least threshold for **both** conclusions
for **every** larger order. We keep $r\ge3$ fixed, not $\ell$; no uniform
constant in $r$, numerical optimal constant, or extension to $r=2$ is asserted.

Prior-art comparison (16 December 2026 UTC): an author check of the
question identifier, title and equivalent path-threshold wording found
no same-scope answer in the results examined. This is a bounded comparison,
not an assertion of priority or an independent literature clearance.

* The proof uses Han and Chen's Theorem 1.1 only to rule out bounded
  forbidden orders in the contradiction sequence. Their formula follows
  from the split count on dividing by two and setting $h=2r-j$.
  We retain their count by ordered matching blocks, block order
  restriction, common-neighbor extension ideas and use of depth-first
  search. Their cubic bound does not imply the proposed linear bound.
* [Han–Chen, Proposition 2.1, p. 3](https://arxiv.org/pdf/2612.24292v1#page=3)
  gives the split count by gaps, admissibility and the use of each
  split edge in an eligible path. Their [Lemma 4.1 and component argument,
  §4.1, pp. 9–10](https://arxiv.org/pdf/2612.24292v1#page=9)
  already compare component densities using the same grouped $j=0,1$
  terms, factorization for $j\ge2$ and strictness from $j=r$.
  The maximal-density component selection also appears in their
  [stability proof, §4.2, p. 10](https://arxiv.org/pdf/2612.24292v1#page=10).
* [Han–Chen, §3.3, Lemma 3.4 and the proof of Lemma 2.1,
  pp. 7–8](https://arxiv.org/pdf/2612.24292v1#page=7)
  use a local $d=t-s$ for each representative sequence, control the
  exceptional matching block and telescope falling factorials. In their
  proof the refinement to at most $2d-1$ choices outside the exceptional
  set provides strictness at $r=3$, $s=t-1$. These are precedents for the
  deficit comparison, not a global core bound: the present weighted loss
  at one transition finds a single core with $d=t-|C|$, and the separate
  bounds on $e(G[U])$ and $e(G[X])$ yield the coefficient $2r+2$.

* [Győri, Salia, Tompkins and Zamora](https://dmtcs.episciences.org/en/articles/5622)
  give earlier matching-based counts and extremal results. They index paths
  by edges; their exact three-edge case is not the range of this result.
  [Zhao and Wang](https://arxiv.org/abs/2607.10779v2) study bounded
  circumference; Han and Chen cite their related extension method.
  The Erdős–Gallai path edge bound is proved in the manuscript for the
  instances used.
* The linear threshold uses a weighted loss at a single transition to
  force high degrees, followed by a second count relative to the actual
  hub deficit $d$. A leading-order estimate with error $o((tn)^r)$
  alone would not suffice when $d=1$.

## Independent mathematical checks

An independent examination of the underlying argument checked the
component-density comparison, the induced-neighborhood bound, the need
to start the core ordering at a prescribed neighbor, and the separation
of the two exterior edge budgets. In particular, the bound on exterior
paths applies to paths starting at attachments, not arbitrary paths.
At $d=0$ the exterior is independent; at $d>0$ the coefficient margin
is $(r-2)(r+1)$, positive already at $r=3$. Counting missing transitions
at more than one position as disjoint would not be valid.

## Reproducible finite tests

The Python checker combines two enumeration methods. It uses integers,
no external data, and explicit failure checks that remain active with
Python optimization enabled.

* It enumerates block words and tests the exact forward difference
  at selected arguments for $3\le r\le10$. An independent recurrence
  extends paths one vertex at a time for $3\le r\le13$, checking the
  split formula, 8,767 strict density comparisons and sampled unit
  and growing deficits. At order $2t+1$ the complete graph beats the
  split graph; the strict coefficient margin also disappears at $r=2$.
* Subset summation over the 32,768 labeled graphs on six vertices with a
  fixed three-three cut gives 29,568 positive weighted losses. The separate
  path-extension enumeration covers every such graph for both two-four and
  three-three cuts (65,536 cases) and exercises all eight path classes.
  Among 512 bipartite masks, 462 have a positive first-transition loss and
  318 have overlapping failures of two transitions.
* The rooted exterior tests check 29,031 admissible cases on five vertices,
  and seven-vertex examples yield single-block counts of 8, 24 and 16.
  Other controls distinguish using the wrong first hub, having too few
  fresh neighbors and overlooking a disconnected component.

These stress tests supplement the written proof. They do not exhaust
large graphs or certify the asymptotic argument.
