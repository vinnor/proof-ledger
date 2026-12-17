# An eleven-vertex exclusion does not force bounded local tournament partitions

**Proved · Written proof with an exact Python certificate.** [Chen and Wang, §10, p. 25](https://arxiv.org/pdf/2612.23355v1#page=25) ask, immediately after Question 10.2, whether excluding $H=\Delta(S_3,C_3,1)$ forces bounded local partitions. The answer is no.

Here $C_3$ is the directed triangle, $S_3=\Delta(C_3,C_3,1)$, and $\Delta(A,B,D)$ puts the arcs between the three blocks in the cyclic directions $A\to B\to D\to A$. For every integer $K\ge1$ and $k\ge0$, there is a nonempty finite tournament with no induced $H$ in which every partition into at most $K$ nonempty parts has a part with local chromatic number greater than $k$. The local number minimizes over orders of that part, measuring tournament dichromatic number on the open neighborhoods of the undirected backedge graph. Each part could choose its own order.

The construction uses balanced maps between layers and additional edges in selected neighborhoods. A finite enumeration rules out an induced copy of $H$ in the resulting ordered graphs. A Ramsey and counting argument then forces one of the parts to contain a monochromatic cyclic configuration that defeats **every** order of that part.

## Reproduction

Run `python3 verify.py` in this directory (Python 3.10 or later, standard library). The [checker](verify.py) uses exact integers to exhaust the finite exclusion cases. It does not simulate or certify the probabilistic existence arguments, which are given in the [paper](paper.tex). This is not Lean formalization or a classification of all exclusions forcing bounded local partitions. See [scope, sources and controls](AUDIT.md).
