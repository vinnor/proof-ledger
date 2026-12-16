# The co-criticality exponent of two equal cycles

**Written proof with exact Python checks.** The answer to
[Attwa, Bishnoi, Fabian and Spiegel, Question 2, p. 23](https://arxiv.org/pdf/2612.23273v1#page=23)
is yes: for every integer $\ell\ge5$,

$$
\alpha(C_\ell,C_\ell)=\frac{1}{\ell-1}.
$$

A co-critical graph here is finite, simple and noncomplete. It admits a red-blue edge coloring with no monochromatic cycle of length $\ell$, but adding any one missing edge makes such a coloring impossible, even with recoloring. The exponent is the infimum of the real $a$ for which infinitely many such graphs satisfy $\Delta(G)\le v(G)^a$.

For fixed $\ell$ and all sufficiently large $n$, the construction gives maximum degree $O_\ell(n^{1/(\ell-1)}(\log n)^{6(\ell-1)})$. The main point is to keep this degree bound even when the graph is completed to a maximal graph admitting a suitable coloring. A chain of negative signal senders forces alternating colors, and paths on its signal edges obstruct any larger monochromatic neighborhood. The result does not assert attainment at the infimum or remove the logarithmic factor.

- [Proof and references](paper.tex)
- [Scope, prior work and checks](AUDIT.md)
- [Finite controls](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12 or later. Only the standard library is needed. The checks cover model gluing, the walk injection, the path-to-cycle step, exponent arithmetic and two small matrix moments. They neither implement the sender theorem nor prove the asymptotic construction.

Rebuild the paper with Tectonic 0.17.0 and the same TeX bundle:

~~~sh
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
tectonic --untrusted paper.tex
~~~

## Contributions

Attwa, Bishnoi, Fabian and Spiegel posed the problem and gave the diameter lower bound. [M. H. Siggers](https://doi.org/10.1002/jgt.20324) proved the negative cycle sender theorem. The alternating construction, its probabilistic analysis and the finite checks were developed with AI assistance (GPT-6.3 Astra High). This is not a formal verification or a claim of priority.
