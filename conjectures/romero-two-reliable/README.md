# Almost regularity under adjacent-edge shocks

**Proved. Written proof with exact Python checks.** This is not a formal proof.

**Source.** Pablo Romero, [*Uniform reliability under dependent failures*, v1, §5, p. 5, unnumbered conjecture](https://arxiv.org/pdf/2612.20479v1#page=5). The probability model and local and uniform definitions are in [§2](https://arxiv.org/pdf/2612.20479v1#page=1); the adjacent-pair specialization is in [§4](https://arxiv.org/pdf/2612.20479v1#page=3).

Fix any nonempty class of all connected simple undirected graphs on $n$ vertices with $m$ edges. For each unordered pair of distinct adjacent edges, independently fire a shock with probability $1-p$ and delete both edges. Shocks may overlap. Let $R_G(p)$ be the probability that the surviving graph on all the vertices is connected.

If $R_G(p)\ge R_H(p)$ for **every** graph $H$ of the class and **every** $0<p<1$, then $\Delta(G)-\delta(G)\le 1$. In fact it suffices that for each $H$ this comparison holds throughout some interval just below one, which may depend on $H$. Ties are allowed. This neither asserts a uniform maximizer exists nor says being almost regular suffices.

[The proof](paper.tex) counts the first nonzero term of the disconnection probability. A suitable balanced competitor beats each unbalanced graph either in the number of shocks needed to disconnect it or in the count of minimal-size disconnecting sets. At floor average degree three, the count must include pairs that separate adjacent cubic vertices without isolating any individual vertex.

Run `python3 -B verify.py` (standard library, Python 3.12+, no arguments or optimization). The script checks all 11,520 competitor parameter pairs at orders 3–42, selected connectivity and exact leading counts, all 27,474 connected labelled graphs of orders 3–6, and controls for overlapping shocks, cubic cuts and strictness. See [audit and limits](AUDIT.md). The finite checks do not prove the theorem for all orders.
