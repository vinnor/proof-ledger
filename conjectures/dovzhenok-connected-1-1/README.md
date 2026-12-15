# Distinct colored copy counts for every connected pattern

**Written proof with exact finite Python checks.** Every finite simple connected undirected graph on at least three vertices, with arbitrary colors on its vertices and edges, has arbitrarily large hosts in which every vertex belongs to a different number of copies of the colored pattern. The hosts use only colors appearing in the pattern.

[Written proof (TeX)](paper.tex) · [Exact finite checks](verify.py) · [Scope and audit notes](AUDIT.md)

## Which question?

This answers [Tatiana Dovzhenok, arXiv:2612.05704v1, §4 Problem 1(1)](https://arxiv.org/pdf/2612.05704v1#page=8), including the strict-palette variant. Here a copy is an actual subgraph with a chosen set of edges, not necessarily induced. For example, a monochromatic triangle contains three monochromatic copies of the three-vertex path. We count copies containing the given vertex in **any** role. No properness restriction is imposed on the coloring.

The theorem gives an infinite family of pairwise non-isomorphic simple undirected hosts by going to increasing orders. It does not prescribe those orders or settle the disconnected or oriented cases.

## How the construction distinguishes vertices

A common device assigns each large class of vertices two row coordinates. Coarse switches order the rows. Fine switches order vertices within a row; a balanced pairing lets that comparison ignore almost all other changes. For non-stars, weighted graph templates distinguish the larger classes, counting even those embeddings in which distinct pattern roles use the same template role. A separate bipartite construction handles stars and counts possible centers on either side.

## Reproduce

Run `python3 -B verify.py` with standard-library Python 3.10+ and without optimization. The exact checks compare image counts, injective maps and role-projected counts for 2,400 total colorings, check star formulas and exercise the coding rules. They do not verify the asymptotic estimates or supply a Lean formalization.

Compile `paper.tex` with pdfLaTeX twice. To reproduce the PDF on the same TeX distribution:

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

## Contributions

Dovzhenok posed the problem and solved the totally colored clique case. An AI-assisted investigation produced the balanced coding and the two constructions; a separate mathematical review checked role mixing, collision controls and the estimates used to order the vertices. The written proof incorporates those checks. No priority claim is made.
