# Paired domination and 3-packing

**Written result with Python checks.** This answers [Problem 2 in §5, p. 13](https://arxiv.org/pdf/1911.04098v1#page=13) of Magda Dettlaff, Didem Gözüpek and Joanna Raczek, [*Paired domination versus domination and packing number in graphs*](https://doi.org/10.1007/s10878-022-00873-y). The proof is mathematical, not a Lean formalization.

## Result

Which finite simple undirected graphs without isolated vertices satisfy $\gamma_{\rm pr}(G)=2\rho_3(G)$? Here $\gamma_{\rm pr}$ minimizes the size of a dominating set whose induced graph admits a perfect matching. The number $\rho_3$ maximizes the size of a vertex set at mutual distances at least four. Distances across components are infinite.

For $n\ge 2$ and $1\le k\le\lfloor n/2\rfloor$, the following recipe gives **all and only** the graphs with $\gamma_{\rm pr}=2k$ and $\rho_3=k$:

1. Start with $k$ disjoint edges. Attach each remaining vertex to one endpoint of any of these edges.
2. Choose an upper template containing every edge from step 1. For $k=1$ use the complete graph. Otherwise split the vertices into $k$ clique bags of size at least two and a possibly empty clique core. Mark one vertex in each bag. Between parts include exactly the edges joining core vertices to unmarked bag vertices.
3. Add any subset of the remaining edges of that template.

These starting and upper graphs are exactly the inclusion-minimal and inclusion-maximal members **within the fixed layer**. Every integer edge count from $n-k$ to $\binom n2-k(n-2)$ occurs for $k\ge2$; the range for $k=1$ is $n-1$ through $\binom n2$. The order-zero graph has both parameters zero. No order-one graph qualifies.

The [paper](paper.tex) also characterizes all graphs attaining the upper endpoint and illustrates the recipe on a connected unicyclic graph. This is a structural characterization, not a polynomial-time recognition algorithm or a claim about the other two questions in §5.

## Reproduce

Run from this directory with Python 3.10 or later (standard library only) and a standard pdfLaTeX installation:

~~~sh
python3 -B verify.py
export TZ=UTC SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
~~~

The [checker](verify.py) enumerates all 33,868 labeled simple graphs of orders zero through six, including 28,264 without isolates. It tests the characterization, extrema and edge spectra for all positive layers in that range, checks the empty and excluded cases, and tests selected eight-vertex templates and every one-edge addition to them. The [audit notes](AUDIT.md) describe the comparisons and negative controls. These finite computations do not establish the unbounded result.

## Credit

The question and the example of a triangle with three pendant leaves are due to Dettlaff, Gözüpek and Raczek. The general inequality and equality on nontrivial trees are due to [Brešar, Henning and Rall](https://pure.uj.ac.za/en/publications/paired-domination-of-cartesian-products-of-graphs/). The interval argument, exposition and computational checks are AI-assisted Proof Ledger work. No priority claim is made.
