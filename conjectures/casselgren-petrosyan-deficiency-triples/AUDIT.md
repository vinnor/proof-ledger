# Verification notes

## Statement and source

[Casselgren–Petrosyan, arXiv:2609.15873v1](https://arxiv.org/html/2609.15873v1#S6), §§1–2 and Problem 6.2 (printed p. 19), asks whether each positive integer triple $k>l>m$ is realized by the total, ordinary local, and weak local deficiencies. The graph here is finite and simple, with ordinary proper integer edge colors and no cyclic wraparound. The three minima are independent: $D$ minimizes total internal holes, $L$ minimizes the maximum vertex hole count, and $W$ minimizes the maximum length of a consecutive internal hole run. Isolates and singletons have zero cost.

The paper proves $W\le\lceil D/2\rceil$ for all such graphs. The single explicit triple $(6,5,4)$ answers the universal existence question negatively. No classification, claim about cyclic colorings, or answer to Problem 6.1 or Conjecture 6.5 is made.

## Proof and prior art

The proof starts from a coloring minimizing total holes. For a gap longer than half the total budget, a two-color exchange at its endpoint shortens that gap and changes at most one color in the spectrum of the other endpoint. The count of holes outside the chosen gap controls both the preceding gap and the other endpoint. The new coloring need not minimize total deficiency.

The same marked-endpoint bichromatic path exchange into a missing color in the allowed incident-color range is described by [Bouchard–Hertz–Desaulniers, §3.2 and Fig. 2 of the author report](https://www.gerad.ca/~alainh/G-2007-14.pdf), [journal DOI](https://doi.org/10.1007/s10878-007-9106-0), for total interval deficiency. [Casselgren–Toft, §2](https://www.diva-portal.org/smash/get/diva2%3A974477/FULLTEXT01.pdf) describe the general interchange. [Giaro–Kubale–Małafiejski, Definitions 2.1–2.2](https://eti.pg.edu.pl/documents/174618/23783336/On%20the%20deficiency%20of%20bipartite%20graphs.pdf#page=3) give the total-hole and pendant-edge formulations.

[The original source](https://arxiv.org/html/2609.15873v1#S5) records $W\le L\le D$, the exact weak value $W=1$ on balanced rosettes (Prop. 5.2), and weak local lower bounds for generalized Hertz graphs (Thm. 5.6 and Cor. 5.7). Prop. 5.1 displays the weak subscript, but its argument and stated linear consequence use ordinary local deficiency; the printed weak reading conflicts with Prop. 5.2 for large balanced rosettes. These family results are not a bound of the form proved in the paper.

[Khachatrian, *Deficiency of Outerplanar Graphs* (2017), Theorem 1 and proof, p. 27](https://journals.ysu.am/index.php/proceedings-phys-math/article/download/vol51_no1_2017_pp022-028/pdf/8217#page=6) ([DOI](https://doi.org/10.46991/PYSU:A/2017.51.1.022)) gives bounds for outerplanar graphs. As [Casselgren–Petrosyan, §1](https://arxiv.org/html/2609.15873v1#S1) note, Khachatrian's proof yields $W\le1$ for outerplanar graphs. His Definitions 4–5, p. 23, use “gap number” for $L$, not $W$; the paper does not assert $L\le1$ for every outerplanar graph.

[Casselgren–Małafiejski–Pastuszak–Petrosyan, *Near-interval edge colorings of graphs* (2025), Prop. 3.3, p. 25, and Thm. 3.4, p. 26](https://www.diva-portal.org/smash/get/diva2%3A1953559/FULLTEXT01.pdf#page=4) ([DOI](https://doi.org/10.1016/j.dam.2025.03.011)) prove near-interval colorability for graphs of maximum degree at most four, and for Class 1 graphs ($\chi'=\Delta$) of maximum degree at most five with no degree-three vertex, respectively. This gives $L\le1$ and hence $W\le1$ on those classes. The older weak upper bounds imply $W\le\lceil D/2\rceil$ on their respective classes: at $D=0$ we have $W=0$, and at $D\ge1$ the ceiling is at least one.

## Independent mathematical check of the underlying argument

A separate independent mathematical audit of the underlying argument checked the pendant-edge definitions, the long-gap budget, and the two endpoint effects. It also checked finite examples independently. This describes the review of the underlying argument, not a new independent review of these package bytes, a computational proof for all graphs, or a claim of historical priority.

## Checker

Run `python3 -B verify.py` with assertions enabled. An assignment to the six possible edges of the labeled $K_4$ uses five available colors and a separate absent-edge symbol. The checker tests every proper assignment in that finite space, including disconnected graphs and isolates. Each repairing exchange is tested for properness and for the target gap bound. It exercises a positive two-edge exchange and rejects an improper single-edge recoloring; it also checks the arithmetic obstruction $\lceil6/2\rceil<4$. It does not compute arbitrary-graph optima or prove the all-graph theorem. Computational checks are supplementary to the written proof.
