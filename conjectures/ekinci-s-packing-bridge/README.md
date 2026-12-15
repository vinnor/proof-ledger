# A twelve-vertex counterexample to the S-packing bridge inequality

**Written proof with exact Python checks.** The bridge inequality in the third bullet of [Boruzanlı Ekinci, Bujtás, Gözüpek and Klavžar, §6, p. 85](https://users.fmf.uni-lj.si/klavzar/preprints/1-s2.0-S0166218X26000533-main.pdf#page=9) fails for a connected tree. For every nondecreasing positive integer sequence $S$ with first two entries $(2,4)$ and $s_3\geq9$, joining two six-vertex paths at their second vertices by one edge $e$ gives a tree $G$ with

```text
χ_S(G − e) = 4,   χ_S(G) = 8,   2χ_S(G − e) < χ_S(G) + 1.
```

Both components of $G-e$ are nontrivial. This settles the universal assertion in the $s_2=4$ regime negatively. It does not decide what happens throughout $s_2=3$, $3\leq s_3\leq10$, or for $s_2=4$, $4\leq s_3\leq8$. Nor does it refute the general half bound or claim minimum order.

- [Written proof](paper.tex)
- [Prior-art and verification scope](AUDIT.md)
- [Standalone checker](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12. The checker exhausts all valid label subsets and proves the exact four optima for this graph and its deletion at constant tails 9 and 8. The written argument proves the full stated tail range, without relying on the checker.

Build the PDF with Tectonic and the same TeX bundle and fonts:

```sh
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
tectonic --untrusted paper.tex
```

## Contributions

Boruzanlı Ekinci, Bujtás, Gözüpek and Klavžar stated the bridge question and proved the general half bound. [Goddard and Xu](https://doi.org/10.7151/dmgt.1642) developed the $S$-packing framework used in the source. The counterexample, counting proof, and standalone checker were prepared with AI assistance (GPT-6.3 Astra High). No priority or formal-verification claim is made.
