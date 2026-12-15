# When is paired domination twice domination?

**Written proof with finite Python checks.** The [paper](paper.tex) gives a characterization on all finite simple graphs without isolated vertices, including disconnected graphs. There is no formal verification claim.

## Question

Dettlaff, Gözüpek and Raczek, [*Paired Domination versus Domination and Packing Number in Graphs*](https://arxiv.org/pdf/1911.04098v1), §5, p. 13, item 1:

> Characterize (γpr, 2γ)-graphs for graph classes other than trees.

Here γ is the **minimum** size of a dominating set and γpr the minimum size of one whose induced subgraph has a perfect matching. Other edges between matching endpoints are allowed. This question is distinct from upper paired domination and from the packing questions that follow it.

## Criterion

Start with a graph on the nonroots. Add independent roots, each adjacent to at least one nonroot and together dominating all nonroots. Keep one probe for each distinct inclusion-minimal closed neighbourhood. A probe lists the roots in its closed neighbourhood.

The graph has γpr = 2γ **if and only if some such construction avoids the following obstruction** (precise incidence tests in Section 1 of the paper). Choose a nonempty set of roots A. Partition the probes listing only roots in A into two kinds of blocks:

- Each red block is covered by the ends of a single edge between nonroots. These blocks label the edges of a tree on A, with each pair of roots witnessed by two different probes of its block.
- Each blue block is sponsored by a distinct root outside A: an edge incident to the sponsor covers that block. Some subfamily of blue blocks has exactly as many possible sponsors in total as blocks, all outside A, and these sponsors include every possible sponsor of a red block.

If an obstruction exists, one also exists with a single partition that works for **every** assignment of one listed root per probe, letting the witnessing tree vary. The tests use neither optimum. The construction is existential: on a three-vertex path the middle vertex works as a root, whereas taking both leaves gives an obstruction.

## Reproduction

From this directory, with Python 3.12 or later (standard library only) and a standard pdfLaTeX installation:

```sh
python3 -IB verify.py
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The [verifier](verify.py) compares the rooted tests with direct optimization on all isolate-free simple graphs through six vertices up to relabelling. It also tests tree selection through five ground elements, four decorated graphs and a 13-vertex example where a particular partition forces a nonempty barrier. See [the audit](AUDIT.md) for exact counts and limits. The general proof does not depend on the computation.

## Contributions

Dettlaff, Gözüpek and Raczek posed the question. The edge–vertex identity, Hall's theorem and Lovász's tree selection principle are prior results; see the bibliography in the paper. OpenAI models assisted with the rooted construction, proof, mathematical review, exposition and executable checks.
