# The four-leaf threshold for tree-convex bipartite graphs

**Written proof with finite Python checks.** Exactly the trees with at most four leaves force the subdivision regularity equality for every bipartite graph convex over that host. The answer is independent of the coefficient field.

[Manuscript (TeX)](paper.tex) · [Audit and scope](AUDIT.md) · [Finite checks](verify.py)

## Question and answer

Yusuf Civan, Zakir Deniz, Oleg Duginov and Mehmet Akif Yetim ask in [Question 36, p. 17](https://arxiv.org/pdf/2410.15213v1#page=17) which trees preserve the equality in their Theorem 3. Fix a finite nonempty tree $T$. The left shore of $B=(X,Y;E)$ is $X=V(T)$, and each right neighbourhood induces a subtree of $T$. The condition in question is

$$
\operatorname{reg}_{k}(S(B)) = |V(B)| - \operatorname{bp}(B).
$$

Here $S$ subdivides each edge once. Regularity is the maximum $j$ with nonzero reduced homology in degree $j-1$ on some induced subcomplex of the independence complex, over a field $k$ ([Definition 8](https://arxiv.org/pdf/2410.15213v1#page=4)). The partition is of **vertices**, not edges.

With two nonempty shores required in each complete bipartite part, the partition number is defined exactly on graphs without isolated vertices. The classification holds on that domain. It also holds on all inputs when singleton parts are allowed; an optimal partition then needs singletons only for isolated vertices. No larger edgeless block is a biclique here. The positive result even allows empty right neighbourhoods. The one-point host is included.

## Why the number of leaves matters

The proof enlarges the class to allow traces of subtrees on the retained left vertices. In a smallest exception, every vertex deletion would lower the partition number. Homological duality and a missing-edge argument force at least five vertices on each shore. Neighbourhood incomparability then leaves only one possible host shape with at most four leaves: two forks joined by a trunk. The columns along that trunk must be overlapping triples. An explicit partition and a counting bound show that deleting the first trunk point does **not** lower the optimum.

For any tree with at least five leaves, choose five and join each consecutive pair cyclically to a new right vertex that also sees the entire remaining tree. The ten marked vertices form a ten-cycle. A simplicial retraction preserves its degree-two independence class; this supplies a witness on the full subdivision, whereas three bicliques cannot cover the marked vertices in a partition. This construction uses every vertex and has no empty neighbourhoods.

## Reproduce

Run in this directory with Python 3.10+ (standard library, assertions enabled):

```sh
python3 -B verify.py
```

The checker exhausts 64 labelled two-by-three incidence matrices and 2,047 nonempty induced masks in a common subdivision over the field of three elements. It checks cyclic examples by direct binary homology, and solves exact vertex partitions for reduced trace families of trunk lengths one to six. These bounded tests do not prove the arbitrary-field classification. This is not a formal verification.

To build the manuscript, use pdfLaTeX twice with standard AMS, geometry, microtype and hyperref packages. With a fixed distribution the following also fixes the timestamp:

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

The proof, exposition and reproducibility checks were developed with assistance from OpenAI models. The question and cited results belong to their respective authors. No priority claim is made.
