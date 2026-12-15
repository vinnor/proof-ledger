# Packing diametral paths in graphs of bounded treewidth

**Proved. Written proof with exact Python checks.** For each fixed nonnegative integer $w$, the maximum number of pairwise vertex-disjoint diametral paths in a finite nonempty simple connected undirected graph of treewidth at most $w$ is computable in polynomial time. The algorithm also returns a maximizing packing.

Arthur M. Farley and Tınaz Ekim ask the bounded-treewidth question in [*Totally Disjoint Diametral Paths*, §5, p. 19](https://arxiv.org/pdf/2606.27451v1#page=19). Their invariant #TDDP is an **optimum**, not a count of solutions. Each path is shortest between endpoints at the graph's unweighted diameter. Even endpoints cannot be shared. The endpoints are not prescribed, and vertices may remain unused. On one vertex the answer is one.

## How the proof works

Label each used vertex by the start of its path. Chosen arcs must increase original-graph distance from that start by exactly one. Exact incoming and outgoing degrees force a perfect matching between successive layers of any one label. Only the start can be in layer zero, so a nonempty label gives exactly one diametral path.

A tree-decomposition table stores that label (or unused status) and two degree bits per bag vertex. Even a start outside the bag is a valid label. Scoring starts only when forgotten prevents double counting across joins. With a supplied decomposition the time is $n^{O(w+1)}$ times a polynomial in its size. At fixed width a decomposition can also be found in polynomial time. Neither diameter nor packing size is fixed. This includes outerplanar graphs, but does not assert fixed-parameter tractability in treewidth or settle the whole proper interval class.

## Reproduction

- [Manuscript](paper.tex): complete algorithm, correctness proof, reconstruction, runtime and comparison with isometric path partition.
- [Audit](AUDIT.md): scope, adversarial cases, related work and test boundaries.
- [Checks](verify.py): run `python3 verify.py` with Python 3.12 or later, standard library only, without optimization. The script compares 350 optimum values and reconstructed witnesses against an independent distance and packing oracle, exercises 732 joins, checks two further examples by oracle alone and rejects four invalid witnesses. These finite tests are not a general proof or a Lean formalization.

For a reproducible build with the same pdfLaTeX installation:

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

## Contributions

The question and the earlier algorithms for 2-paths and threshold graphs are due to Farley and Ekim. The source-label argument and initial test program arose in an AI-assisted investigation. The exposition incorporates the layer-matching argument from independent review, and the checks extend the original value tests to witnesses. The manuscript credits Bodlaender's decomposition algorithm and the related isometric partition method of Chakraborty, Defrain, Foucaud, Mari and Tale. No priority claim is made.
