# Audit notes: upper paired domination

## Scope and prior results

Alizadeh and Gözüpek define the upper parameters on page 1 of the [journal paper](https://dmtcs.episciences.org/articles/7331/download), state Theorem 19 on page 13 and ask about dropping the cactus condition on [page 14](https://arxiv.org/pdf/2104.02446v3#page=14). The examples satisfy all the conditions in the question, even with connectedness imposed. The complete bipartite part has edges on several 4-cycles, so these examples are not cacti. They refute necessity, not sufficiency, of the component list.

The same paper credits Henning and Pradhan for the general inequality in Lemma 6 and Corollary 6.1. The manuscript gives the matching argument for this bound. The contribution is an explicit family attaining it outside the component list. An earlier bounded literature screen (13 December 2026) found no prior resolution of that extension. A search result is not a priority claim.

The row graph is the folded 5-cube (the 5-regular Clebsch graph). In each antipodal pair of binary 5-tuples take the even-weight representative; a one-bit change followed by complementation changes four bits. For a nonempty independent set $I$ in a vertex-transitive graph $H$, [Huajun Zhang, Proposition 2.3, p. 3](https://arxiv.org/pdf/1007.0655v1#page=3) gives $|I|/|N_H[I]|\le\alpha(H)/|V(H)|$. Here the closed neighborhood is $I\cup N_H(I)$ and the ratio bound is $5/16$. The manuscript proves this special case directly. The ratio concerns independent sets, not the paired domination question.

## Independent review of the original argument

A separate mathematical review of the construction checked the following points. This summary concerns the reasoning, not a formal proof or a certification of the code.

* **Matching versus induced matching.** Additional edges on the selected vertices are permitted. Minimality must survive arbitrary rematching. In the construction each vertex of $X$ forces its mate in $B$ to remain in any dominating subset of $A\cup B$. The independent part $B$ needs all of $A$ as partners.
* **Expansion.** A maximum independent set of the row graph has size five. A uniform translate meets an independent set $I$ together with its neighbors in at least $|I|$ vertices, or replacement by $I$ would enlarge it. Averaging gives $5|N_H(I)|\ge11|I|$. For $I\ne\varnothing$, the integer surplus $|N_H(I)|-2|I|$ is positive.
* **Witnesses.** Ordinary minimality uses closed neighborhoods, not the open-neighborhood notation on page 3 of the source. A nonisolated selected vertex needs an external witness. There are at most sixteen nonisolated selections in $A$, at most sixteen selections in $B$ with a witness in $A$, and at most one selection per side of $X$ with an external witness in $X$.
* **Vacancies.** A double pair forces a distinct vacant pair, but these vacancies must not be added to the count in a block: the same index might occur in both counts. If no $A$ vertex is selected, the injection alone suffices. If no $X$ vertex is selected, minimality forces exactly $B$.

The present exposition counts only the side opposite one selected $X$ vertex. If $I$ is the nonempty set of rows with isolated selected $A$ vertices, the corresponding block has at least $L|N_H(I)|-1\ge2L|I|+19$ vacant pairs. If no selected $A$ vertex is isolated, the block for a single selected row has at least $5L-17\ge83$ vacancies. These bounds use the one-per-side observation above. The universal argument is in [the paper](paper.tex).

## Exact Python checks and limits

The [checker](verify.py) represents open neighborhoods by integer bit masks. It cross-checks row adjacency in two descriptions: symmetric difference of size four on even five-bit labels, and Hamming distance three or four after dropping the parity bit. Exhausting all row subsets gives this independent-set histogram:

| Size | Number of open neighbors | Count |
|---:|---:|---:|
| 0 | 0 | 1 |
| 1 | 5 | 16 |
| 2 | 8 | 80 |
| 3 | 10 | 160 |
| 4 | 11 | 80 |
| 4 | 12 | 40 |
| 5 | 11 | 16 |

At $L=20,21$ the checker tests graph symmetry, connectedness, absence of triangles, degrees, edge counts (295,040 and 325,248), independent domination by $B$, the explicit matching, forced mates and repeated neighborhood patterns. It measures each block for both sides and all 392 nonempty independent row sets, including singleton rows. It does not search arbitrary dominating sets in these large graphs.

For small graphs the script exhausts vertex subsets, compares ordinary minimality with the closed-witness test, allows all perfect matchings and checks inclusion-minimality against all proper subsets:

* $K_2$, $C_5$ and their disjoint union attain equality; $C_4$ has strict inequality.
* A four-vertex path inside $C_5$ is minimal paired dominating. On the path as a graph in its own right, removing either matched pair from the full path fails to dominate, yet keeping just the middle edge works. Testing only fixed-pair deletions would give the wrong conclusion.
* Replacing the row graph by $C_5$ at $L=1$ admits an independent set of eleven vertices, exceeding the intended bound of ten. Every independent set extends to a maximal independent set, which is minimal dominating. This negative control illustrates why the row graph matters.
