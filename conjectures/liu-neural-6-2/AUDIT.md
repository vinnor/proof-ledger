# Scope, sources, and verification

## Exact source

[Weida Liu, arXiv:2612.03391v1, Definitions 2.1–2.2 and Open Problem 6.2](https://arxiv.org/pdf/2612.03391v1) asks for some n ≥ 5, a closed convex code whose words all have size at most three, and one absent non-maximal face whose addition makes the code not closed convex. The code is obtained from all of Euclidean space and includes the empty word. The compact realization is within scope, including lower-dimensional sets. The proposed example has thirteen labels and 39 words; the augmented code has 40 words, including the one proper face `AC ⊊ ACG`, and both have maximum word size three.

## Prior results and attribution

- [Gambacini–Jeffs–Macdonald–Shiu, arXiv:1912.00963v3, Theorem 3.2, Lemma 3.3, and Remark 3.4](https://arxiv.org/pdf/1912.00963v3) establish non-monotonicity by adding the triple `278` to a code whose maximum word size is five. They force a full-dimensional sunflower center in a planar restriction, where a line obstruction rules out the augmented code.
- [Liu, Theorem 1.2](https://arxiv.org/pdf/2612.03391v1#page=2) gives a five-label example with maximum word size four. [Theorem 4.4, p. 6](https://arxiv.org/pdf/2612.03391v1#page=6) supplies the crossed-chord formula used here and uses the line obstruction from Lemma 4.2. [aiXiv:2612.01627](https://aixiv.online/abs/2612.01627) indexes Liu's size-four result, not an independent size-three case.
- [Jeffs–Lienkaemper–Youngs, arXiv:2011.03572v2, Theorem 1.1 and §4](https://arxiv.org/pdf/2011.03572v2) establish segment order-forcing and study the open-convex embedding dimension. Their path technique is credited; their open-convex dimension examples are not the required failure of closed convexity.
- [Chan–Johnston–Lent–Ruys de Perez–Shiu, arXiv:2011.04565, §§4–5](https://arxiv.org/pdf/2011.04565) provide obstructions to closed convexity, including the size-three non-closed-convex code C6, and in Remark 5.4 list additions preserving its already non-closed-convex state. These are not a closed-to-nonclosed augmentation. [Cruz–Giusti–Itskov–Kronholm](https://pmc.ncbi.nlm.nih.gov/articles/PMC6768430/) establish monotonicity for open convexity.

### The earlier version of Theorem 3.2

[arXiv:1912.00963v1, Theorems 3.2 and 3.7](https://arxiv.org/pdf/1912.00963v1#page=4) claimed that the size-three code obtained by adding `14` and `35` was not closed convex. In fact, its enlarged code has this compact planar realization. Put sets 1, 2, and 3 on the horizontal axis with respective intervals [−3, 0], [−2, 2], and [0, 3]. Take set 4 to be the closed triangle with vertices (−3, 0), (−1, 0), and (0, 1), and set 5 its reflection across the vertical axis. On their union along the horizontal axis the words from left to right are `14, 124, 12, 123, 23, 235, 35`. Off that axis the nonempty words are `4`, `5`, and `45` (only at the common apex), and the empty word occurs outside the sets. This is exactly the enlarged code in v1.

The [arXiv v2 record](https://arxiv.org/abs/1912.00963v2) notes the correction to Theorem 3.2. The replacement has maximum word size five, as does v3, so it does not settle Liu's size-three question.

## Verification scope

The displayed rows have the same union as the exact checker: 39 words including the empty word, increasing to 40 upon adjoining `AC`. The checker isolates all plane trace words by partitioning into rational vertical slabs and including critical lines, boundaries and exterior intervals. It checks the mixed-point separation bounds, the single addition of a proper face (hence the unchanged simplicial complex), partner paths, sunflower intersection data, and negative controls.

The proof of closed nonrealizability in arbitrary finite dimension is written; it does not rely on a search in bounded dimension or on a Lean formalization. The specific contribution is the size-three code, its compact two-plane realization, and the use of the added pair to synchronize affine hulls in arbitrary finite dimension. The geometric precedents are cited at the steps where they are used.

The certificate runs under Python 3.12 in isolation, with and without optimization. The four-page PDF builds reproducibly with Tectonic 0.17.0 using the settings in the [README](README.md).
