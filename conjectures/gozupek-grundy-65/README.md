# When must an optimal greedy packing colouring use a larger first class?

**Written characterization with exact finite Python checks.** This answers [Gözüpek and Peterin, Problem 6.5](https://arxiv.org/pdf/2409.00697v2#page=14) for all finite simple connected graphs of diameter three.

[Proof (TeX)](paper.tex) · [Exact checks](verify.py) · [Scope and audit](AUDIT.md)

## What is being characterized?

Process the vertices in any order. Give each vertex the smallest positive colour $j$ for which no earlier vertex of that colour lies within distance $j$ in the original graph. The maximum number of colours used over all orders is the Grundy packing chromatic number. The first class is always an independent dominating set. Must some maximizing order begin with a *minimum* such class, of size $i(G)$?

Not always. Theorem 1 gives an if-and-only-if test for when **every** optimum has a larger first class. A tie with even one minimum-first optimum excludes the graph. The test uses neighbourhoods and independent domination on smaller induced subgraphs. It does not ask for the optimal colour count as input.

## How to read the criterion

Think of the second class as a set of centres whose closed neighbourhoods are disjoint. Each needs a neighbour in the first class. Every vertex more than two steps from all centres must also be in the first class. These requirements produce candidate supports. An independent support has an **excess**: the extra cost, above $i(G)$, of extending it to an independent dominating set.

With $p$ the largest possible number of centres, seek a threshold $2\le b<p$:

* No support on at most $b$ centres extends to a minimum first class.
* Some support on $t<b$ centres has excess at most $b-t$.

The first test blocks every competitive minimum first class. The second supplies a strictly better order. The proof converts the two tests into containment and avoidance of minimal vertex patterns, and gives an exponential subset algorithm.

## Why ties matter

Theorem 3 constructs graphs from rows of cells. With six rows and two disjoint edges on the four cells of row one, the graph has 30 vertices and $i(G)=6$. The only optimal pair of first and second class sizes is $(7,1)$. With five rows and one edge plus an isolated vertex in row one, both $(5,2)$ and $(6,1)$ are optimal, but $i(G)=5$, so that graph does **not** qualify.

[Problem 6.4](../gozupek-grundy-64/README.md) concerns a different equality. Its published 15-vertex exception has an optimum with a minimum first class; the checker includes it as a negative control for Problem 6.5.

## Reproduction

Use Python 3.10 or later (standard library, assertions enabled) and pdfLaTeX:

```sh
python3 -B verify.py
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
```

The checker compares the criterion with direct greedy execution on 49 graph representatives and 31,584 orders, checks deletion states, and examines selected larger examples. These finite calculations are neither a formalization nor the proof of the general characterization.

## Source and contributions

Didem Gözüpek and Iztok Peterin, [*Grundy packing coloring of graphs*](https://doi.org/10.1016/j.dam.2025.03.024), Discrete Applied Mathematics 371 (2025), 17–30. Numbering follows [arXiv:2409.00697v2](https://arxiv.org/abs/2409.00697v2). The greedy algorithm and earlier diameter-three optimization formula are theirs. AI-assisted development supplied the neighbourhood criterion, row construction, analysis of ties and finite verifier. No priority claim is made.
