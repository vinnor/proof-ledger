# Six packing labels and four ordinary colors

**Written proof with exact Python checks; not a Lean formalization.** For every finite simple undirected graph with no four-clique, packing chromatic number at most six implies ordinary chromatic number at most four. In particular, the triple (clique number, chromatic number, packing chromatic number) cannot be **(3, 5, 6)**.

This proves [Brešar, Klavžar, Rall and Wash, Conjecture 3.7, p. 13](https://users.fmf.uni-lj.si/klavzar/preprints/pack-chromatic-final.pdf#page=13), also restated in [the packing-coloring survey, §8, Conjecture 1](https://doi.org/10.7151/dmgt.2320). It does not settle the authors' adjacent speculation about the triples (k, k+2, k+3) for arbitrary k ≥ 3.

The source's Lemma 3.5 and Theorem 3.6 already use critical graphs, removal of packing classes and local distance forcing around odd cycles for clique number two. [The proof here](paper.tex) sets aside the independent vertices labeled 1. Brooks' theorem reduces any obstruction to three-coloring what remains to a graph with a degree-four vertex. Its closed neighborhood uses all five remaining labels. Counting edges to vertices at distance two, first from the inside and then from the outside, shows that the second layer has at most one vertex. The absence of a cut vertex excludes every more distant vertex, making the obstruction itself three-colorable.

Run `python3 -I -B verify.py` (Python 3.10 or later). [The checker](verify.py) exhausts two local packing tests and the labeled six-vertex graphs, with positive and negative controls. The checks do not establish the unrestricted theorem. [Audit notes](AUDIT.md) give the hypotheses and exact counts.
