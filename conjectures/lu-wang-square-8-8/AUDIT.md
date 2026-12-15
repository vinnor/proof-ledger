# Audit: Lu–Wang Conjecture 8.8

## Exact scope and prior art

The source is [Lu–Wang v1, §8](https://arxiv.org/html/2612.15150v1#S8), specifically Conjecture 8.8 and Proposition 8.9 with Claim 5. An ordinary colouring of the square is intended. The obstruction uses the same strict comparison for every integer t ≥ 8000 and arbitrarily large maximum degree at each such t. It negates the original nested quantifiers with one fixed ε = 9/100. The proof does not assert anything about the asymptotically optimal coefficient, the separate complete-minor Conjecture 8.6, or the planar theorem.

[Havet–van den Heuvel–McDiarmid–Reed, §6](https://arxiv.org/pdf/0807.3233v2#page=30) give the four-group ancestor, not a valid biclique-minor exclusion for all large numbers of groups. Lu and Wang credit that example, explain the failure of its direct large-t extension (Proposition 8.7), and prove the correct t^(2/3) scale (Proposition 8.9). The present proof uses their graph, simplicial completion and early branch-set count. Its change is the incoming-wedge bound on the sum of squared memberships. No priority is attributed to the shared construction or to identifying the exponent.

## Proof audit surface

The historical independent breaker review covered the same line-graph estimate and construction. Any release requires independent review at the release candidate's own exact bytes. In the line graph, branch vertex sets are disjoint; after interpreting the labels as edges of the complete graph, the branch edge sets are disjoint but their endpoint sets may overlap. The orientation uses an independent spanning tree inside each branch graph and counts repeated roots with multiplicity. A triple supports at most one incoming wedge. In the completion, a group vertex has a clique neighbourhood of size strictly less than t: it cannot be a singleton branch and its removal otherwise preserves both connectivity and the prescribed cross adjacencies. The maximum degree is measured in the original graph, before completion, and can exceed any assigned threshold without undermining the minor proof.

## Executable controls

`verify.py` uses only the standard library and exact integer arithmetic. It checks both integer inequalities at 12,004 parameter values against five degree thresholds each; all 59,049 partial orientations of K5; 1,800 labelled K2,2 models in L(K4) and 55,872 rooted-tree selections (49,680 with repeated roots); and 25 small incidence graphs. It includes strict-equality and bad-parameter controls, a doubled-edge orientation that breaks the wedge count, and controls showing why simpliciality and the strict degree bound matter. The program deliberately refuses Python's `-O` setting. These are regression controls, not exhaustive proof.

Reproduce with `python3 -I -B verify.py` and `tectonic --untrusted paper.tex`. No generated files are required.
