# Width-uniform clique aggregation from a contraction sequence

**Proved. Written proof with exact Python checks.** This answers
[Open Question 10 of Bourneuf, Crane, McKellips, Sullivan and Thomassé,
*Clique Aggregation in Hereditary Graph Classes*, v1, p. 9](https://arxiv.org/pdf/2612.27179v1#page=10).

For every accuracy $0<\varepsilon<1$, given a finite simple $n$-vertex
graph and a supplied contraction sequence of width at most $k$, there is
a deterministic algorithm that outputs a family of vertex sets. Every
clique is wholly contained in some member, and each output member $X$
spans at least $(1-\varepsilon)\binom{|X|}{2}$ edges. The time to write
the family, as well as compute it, is $f(k)n^{g(1/\varepsilon)}$ for
computable functions $f,g$: the exponent of $n$ does not depend on $k$.
The empty and one-vertex inputs are trivial, and for $\varepsilon\ge1$
the whole graph is a valid output.

The [proof](paper.tex) uses balanced partitions of the supplied sequence.
A collection of pairwise complete large parts gives a dense padding set.
When no such collection exists, the graph of mixed pairs bounds the number
and size of the recursive subproblems. The algorithm does not need to
find a contraction sequence, and the parameter functions are not meant
to be practical.

See the [scope, credits and audit](AUDIT.md). To run the exact finite
controls with ordinary Python 3 (standard library only):

```sh
python3 -B verify.py
```

The checker tests the support, mixed-pair and padding arguments on finite
instances. It does not execute the full algorithm or establish the
asymptotic theorem, which is proved in the text. This is not a Lean package.
