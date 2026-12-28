# The edge extremum for eternal distance domination

**Written result with Python checks.** [Clow and van Bommel, Question 8.3](https://arxiv.org/pdf/2308.00054#page=12), ask for the most edges in an $n$-vertex graph with eternal distance-$k$ domination number $t=\lceil n/(k+1)\rceil$. For positive $n,k$, the answer on finite simple graphs, not necessarily connected, is:

| Case | Maximum edges |
|---|---:|
| $t=1$ | $\binom n2$ |
| $t\ge2$, $k=1$ | $\binom{n-t+2}2-1$ |
| $t\ge2$, $k\ge2$ | $\binom{n-t+1}2$ |

All guards may move, and several may occupy the same vertex. The maximum is the same whether the defense must respond online or its choices may depend on the entire finite attack word. We do **not** assert that the two guard numbers agree on every graph, or solve a general connected-only variant for $k\ge2$, $t\ge3$.

The [paper](paper.tex) proves an edge inequality for occupied-path relays when $k=1$. For larger radii it uses the classical independence bound on the graph power. A clique with isolates, or a clique missing one edge with isolates, gives the sharp result in the respective cases. See [scope, attribution and audit details](AUDIT.md).

Run `python3 -B verify.py`. The [checker](verify.py) exhausts the bounded path residue in the relay proof (2,196 instances including repetitions). Separately it computes both games on all labeled graphs through order four and radii 1–3 and checks failing examples. It is not a Lean formalization.
