# Upper paired domination in triangle-free graphs

**No.** The [question on page 14](https://dmtcs.episciences.org/articles/7331/download#page=14) of Alizadeh and Gözüpek asks whether their Theorem 19 extends from triangle-free cacti to all triangle-free graphs. We give connected counterexamples to the proposed extension. The cactus theorem itself is unaffected.

**Verification: written proof with exact Python checks.** See the [paper](paper.tex), [checker](verify.py) and [audit notes](AUDIT.md).

## What fails

A dominating set meets every closed neighborhood. A paired dominating set must also admit a perfect matching in its induced subgraph. The upper numbers $\Gamma$ and $\Gamma_{\rm pr}$ maximize the size of an inclusion-minimal set for the respective property.

For a nonempty finite simple triangle-free graph without isolated vertices, the proposed equivalence is that $\Gamma_{\rm pr}=2\Gamma$ holds **if and only if** each component is a single edge or a pentagon. The equality does not force that component list:

| Connected example | Order | Minimum degree | $\Gamma$ | $\Gamma_{\rm pr}$ |
|---|---:|---:|---:|---:|
| Every integer $L\ge20$ | $96L$ | $10L+1$ | $32L$ | $64L$ |
| $L=20$ | 1,920 | 201 | 640 | 1,280 |

The construction has three equal parts $A,B,X$. The independent part $B$ dominates. In any dominating subset of $A\cup B$, every vertex of $X$ forces its unique neighbor in $B$ to stay. Matching all of $B$ then requires every vertex of $A$. This gives a minimal paired dominating set twice as large as $B$. To show that $B$ is as large as any minimal dominating set, the proof counts vacant pairs across the matching between $B$ and $X$. An expansion inequality on sixteen rows forces enough vacancies to offset all extra selections.

## Reproduce the finite checks and typeset the proof

Run in this directory with Python 3.12 or later (standard library) and pdfLaTeX with Latin Modern, AMS, geometry and hyperref:

~~~sh
python3 -B verify.py
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
~~~

The checker exhausts all 65,536 subsets of the row graph, tests small positive and negative examples, and checks the graph, matching, neighborhoods and counting bounds at $L=20,21$. It does **not** enumerate the minimal dominating sets of either large graph. The argument for arbitrary selections and all $L\ge20$ is in the manuscript, not a formal verification.

## Source and credit

Hadi Alizadeh and Didem Gözüpek, [*Upper paired domination versus upper domination*](https://doi.org/10.46298/dmtcs.7331), DMTCS 23:3 (2021), no. 17, Theorem 19 and the subsequent question; [arXiv version](https://arxiv.org/pdf/2104.02446v3#page=14).

The research system was designed and directed by vinnor. AI agents developed the construction, its proof and finite checks. An independent agent reviewed the original mathematical argument. GPT-6.3 Astra prepared the present exposition and extended the checks. No claim of priority, smallest order or complete classification is made.
