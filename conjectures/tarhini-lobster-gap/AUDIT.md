# Audit notes: packing colouring gap four

## Scope and prior work

The target is [Tarhini and Gözüpek, arXiv:2605.16680v2](https://arxiv.org/pdf/2605.16680v2), Definition 1 (p. 2) and §7, Problem 1 (pp. 20–21). In §7 (p. 21) the authors report examples with $c_T\le1$ and gap three.

G. Argiroffo, G. Nasini and P. Torres, [*The packing coloring problem for lobsters and partner limited graphs*](https://doi.org/10.1016/j.dam.2012.08.008), Discrete Applied Mathematics 164 (2014), 373–382, Theorem 3.8, prove $\chi_\rho(T)\le15$ for $c_T\le1$. Their proof already uses the low-colour pattern seen in our full-tree colouring: arm centres 1, their leaves 2 and 3, the high-degree off-path neighbour 2 and its leaves 1. This bounds the packing chromatic number, not the proposed three-unit **drop** under deletion. The counterexample does not use that bound or claim the colouring pattern as new.

No result about the smallest example, a sharp universal bound or Problems 2–3 is claimed. A search by source identifier, title and lobster terminology did not establish a prior resolution; it cannot establish priority.

The parameter counts neighbours outside a central path whose degree in the **whole tree** is at least four. There is no restriction on the degrees of path vertices. The constructed tree has 90 vertices, 89 edges, path degrees $(8,9,10,9,8)$ and one additional degree-eight vertex $h$. Any path within distance two of every vertex contains both endpoints of the displayed five-vertex path: omitting either leaves a leaf in another arm at distance at least three. Thus the value $c_T=1$ is not an artefact of the chosen path.

## Independent review of the construction

An earlier independent mathematical check of this construction confirmed the arm count, both colourings and the disjoint endpoint obstruction. It also checked the lower bound by a rooted-tree recurrence. This summarizes the mathematics, not a claim of formal certification.

- Of seven arms, at most four can contain a high colour and at most two can have centre colour 2 or 3. These exclusions may overlap. An untouched arm forces its host above 3.
- For the three neighbours $v_1,h,v_3$ of the middle path vertex, the forced leaf colours at distance three forbid **3 but not 2**. Colour 1 is impossible by the seven pendant leaves. Pairwise distance two allows at most one of the three to use 2.
- After the middle deletion the two components of order 30, one star of order 8 and seven stars of order 3 account for all 89 remaining vertices. Reusing colours across components is legal, as in the disconnected examples of §6 of the source.
- The two endpoint subtrees are disjoint. Any deletion leaves at least one fully intact; its internal distances remain unchanged. This is why the drop of four at the middle is also the **maximum** drop.

## What the executable checks

[verify.py](verify.py) builds the tree, checks the displayed path, and recomputes distances by breadth-first search for the full tree and the middle deletion. For every unordered pair of endpoints (including coincident endpoints), the excess $d(u,w)+d(w,v)-d(u,v)$ equals twice the distance of $w$ to the unique path between $u$ and $v$. Testing this quantity on all vertices finds 484 central paths, including 196 diameters; each has $c_T=1$. The two explicit colourings are tested on every same-colour pair in every component. Negative controls include conflicts at distances 1, 2, 3 and 4, a colour outside the palette, a missing vertex and an erroneously retained deleted vertex.

The first lower-bound check enumerates allowed colour pairs on each arm host and an adjacent core vertex. It keeps conflicts between different arms for high colours anywhere and for colours at least two on centres. Dropping other cross-arm constraints can only enlarge the possible set. Of 2,704 core assignments surviving the projections and pendant exclusions, none meets all core distances.

A separate dynamic program does not use these projections. A state stores the nearest distance to each colour $i$ from the subtree root, capped at $i+1$, also used for absence. A child increases its distances by one before the cap. Every new cross path runs through the current root, so its two nearest distances must sum to at least $i+1$ in each coordinate. This is necessary and sufficient; taking the coordinatewise minimum then gives the combined state. Keeping every feasible state proves the recurrence by induction. For each directed edge from $u$ to $v$, the program can compute the states on the $u$-side when the edge is cut. Deleting $v$ leaves one such component for every neighbour $u$; the forest is colourable exactly when all their state sets are nonempty. The checks reject seven colours on the tree and three after each possible deletion, and accept four after deleting the middle vertex. For palettes of size one through three, the program compares the recurrence with direct enumeration on five small trees and every single deletion in each. These controls include both feasible and infeasible instances.

The [written proof](paper.tex) is independent of the program.
