# Two-colour Ramsey simplicity at a fixed multiple of $n^{-1/2}$

**Written result with Python checks.** At exactly $p=1/(10\sqrt n)$, a random graph $H\sim G(n,p)$ is asymptotically almost surely 2-Ramsey simple: $s_2(H)=2\delta(H)-1$. Here $s_2(H)$ is the smallest minimum degree of a subgraph-minimal 2-Ramsey graph for $H$.

[Boyadzhiyska, Clemens, Das and Gupta](https://doi.org/10.1017/S0963548324000385) ask in published Question 6.2 whether nonsimplicity holds throughout the range bounded below by $\Omega(n^{-1/2})$ and above by $O(\sqrt{\log n/n})$. The fixed positive coefficient 1/10 lies in that range and gives a negative answer. It does **not** answer the distinct question for p√n → ∞ or locate a transition.

The [proof](paper.tex) uses the authors' sufficient pattern criterion (Proposition 3.3), their well-behavedness lemma (Lemma 4.6), and their parallel classes of cliques and greedy isolate-backed component embedding (first-bound proof of Theorem 5.1(c), §5.1). Here the random graph a.a.s. has growing positive minimum degree, so the isolate-free simplicity definition applies. The extension is that every neighbourhood typically has enough isolated vertices and only small, possibly cyclic components even at the fixed positive coefficient. The grid and packing methods are inherited, not claimed as new.

Run `python3 -B verify.py` to reproduce the exact finite packing checks (degrees 1–40, 385429 capacity/component profiles). These [checks](verify.py) neither sample random graphs nor prove an asymptotic statement. See [audit and source boundaries](AUDIT.md). This package is not a Lean formalization.
