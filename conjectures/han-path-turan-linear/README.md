# A linear threshold for counting even paths

**Proved · Written proof with exact Python checks.** This answers
[Han and Chen, Question 5.1, p. 11](https://arxiv.org/pdf/2612.24292v1#page=11).

For each fixed integer $r\ge3$ there is an integer $b_r>0$ such that for
every integer $\ell>r$ and all integers $n\ge b_r\ell$, the unique
$n$-vertex $P_{2\ell}$-free graph maximizing the number of $P_{2r}$ copies
is the join $K_t\vee I_{n-t}$ up to isomorphism, with $t=\ell-1$.
The maximum is

$$
\frac12\sum_{h=r}^{\min(t,2r)}\binom{h+1}{2r-h}(t)_h(n-t)_{2r-h},
$$

where $(x)_j$ denotes the falling factorial. Graphs are finite, simple and
undirected. The path subscript counts vertices. Copies need not be induced;
a path and its reversal count once. Both the exact formula and uniqueness
hold throughout this range. No numerical value for the best $b_r$ is claimed.

The [proof](paper.tex) counts missing transitions between successive edges
in a path's perfect matching. It finds a core of almost universal vertices,
then compares the cost of each missing core vertex with the possible gain
from paths using edges outside the core.

Run `python3 -I -B -S verify.py` with Python 3.12 or later. The
[checker](verify.py) tests finite identities, small graphs and failure
cases; it does not prove a uniform threshold. See the
[audit](AUDIT.md) for scope and prior work. This is not a Lean verification.

Build the manuscript using Tectonic 0.17.0 with the pinned TeX bundle:

```sh
export SOURCE_DATE_EPOCH=1797033600 TZ=UTC FORCE_SOURCE_DATE=1
tectonic --untrusted -b https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper.tex
```
