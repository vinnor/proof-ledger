# Scope, prior art and audit

## Original question and exact scope

[Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan and
Stéphan Thomassé, *Clique Aggregation in Hereditary Graph Classes*, v1](https://arxiv.org/abs/2612.27179v1)
define an aggregator in [Definition 1, p. 1](https://arxiv.org/pdf/2612.27179v1#page=2)
and ask for the algorithm in [Open Question 10, p. 9](https://arxiv.org/pdf/2612.27179v1#page=10).
The theorem covers finite simple graphs with a **supplied** width-at-most-$k$
contraction sequence. It writes the whole family of vertex sets, each
inducing at least $(1-\varepsilon)\binom{|X|}{2}$ edges, and every clique
lies entirely in a returned set. The time includes output cost; a computable
function of $k$ multiplies a polynomial in $n$ whose exponent depends only
on $1/\varepsilon$. Small inputs are handled directly. This is not a
statement about recovering the sequence, a stronger uniform clique-query
algorithm, a strong or biclique aggregator, or the hereditary-class
Conjecture 2.

## Prior work and dependencies

- [Alon et al., *Aggregating maximal cliques in real-world graphs*, VLDB 2026](https://www.microsoft.com/en-us/research/publication/aggregating-maximal-cliques-in-real-world-graphs/)
  introduced clique aggregation; the general bounds do not give the
  width-uniform polynomial algorithm in Question 10.
- [Bourneuf et al., §1.5 and §7](https://arxiv.org/pdf/2612.27179v1)
  already give an aggregation algorithm for cographs, the width-zero
  setting discussed in the source. That is not a solution for arbitrary
  supplied width $k$ with an exponent independent of $k$.
- [Bonnet, Foucaud, Lehtilä and Parreau, *Neighbourhood complexity of
  graphs of bounded twin-width*, Theorem 1](https://doi.org/10.1016/j.ejc.2023.103772)
  bound the number of neighborhood traces on a nonempty set linearly
  in its size for each fixed width. Since shattering requires every
  subset as a trace, this gives bounded VC-dimension for the hereditary
  class of graphs of twin-width at most any fixed $k$.
  [Bourneuf et al., Theorem 6 and Corollary 13](https://arxiv.org/pdf/2612.27179v1)
  therefore already give polynomial-size aggregators, even uniformly
  strong ones, in each such fixed class. The degree of the polynomial in
  that statement may depend on the class. Independently,
  [*Twin-width III*, Theorem 20](https://arxiv.org/abs/2007.14161v2)
  gives the strong Erdős–Hajnal property with a width-dependent
  constant; this implies the dense Erdős–Hajnal property used in
  Bourneuf et al., Theorem 8, another fixed-class route.
  Neither implication gives the width-independent time exponent required
  by Question 10. That exponent for explicit ordinary aggregation from the
  supplied sequence, not fixed-class polynomial aggregating, is the
  contribution here.
- [Bergé, Bonnet, Déprés and Watrigant, *Approximating Highly Inapproximable
  Problems on Graphs of Bounded Twin-Width*, STACS 2023, p. 10:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol254-stacs2023/LIPIcs.STACS.2023.10/LIPIcs.STACS.2023.10.pdf#page=4)
  supply the constructive balancing step at every partition size. The
  argument needs only an upper bound on the size of a part and on the
  mixed-pair degree. The proof applies this result to restrictions of the
  original witness, not iteratively to width-increased witnesses.
  [Bonnet, Geniet, Kim, Thomassé and Watrigant, *Twin-width II: Small
  classes*, §3, Lemma 20](https://arxiv.org/abs/2006.09877v1) give the
  underlying versatile-tree construction. Bourneuf et al., §5.2, pp. 28–29,
  already branch on an anticomplete pair or use a dense set to pad small sets.
  Here the balanced partitions organize the two cases and control the
  support enumeration and recursion so that the time exponent is
  independent of the supplied width.

## Independent research audit and finite controls

An independent mathematical review of the research proof checked that
balancing is constructive with a uniform polynomial exponent, that
restricting the original contraction sequence preserves the width bound,
and that both branches retain or cover every clique. The review also
checked the dense padding estimate allowing overlaps, the red-component
support count, the shrinkage bound, and the separation of the two
parameters in the time bound, including explicit output. Historical
independent finite controls covered all 53,248 five-vertex graph and
partition pairs and 37,180 equal-block padding triples. The written proof
and its finite controls originate in the Proof Ledger research effort.

The standalone checker retains the exact original finite controls: 4,833
graph-partition supports, 7,489 trigraph supports and 4,180 equal-block
padding cases. It includes cases showing why red neighbors cannot be ignored
in the missing-degree bound and why the unpadded $1/q$ estimate need not
apply after padding. The checker requires assertions and rejects optimized
Python. These tests are finite checks of ingredients, not execution of the
huge-constant recursive algorithm or a proof by enumeration of all
dimensions. No Lean verification is claimed.
