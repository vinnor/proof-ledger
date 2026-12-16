# A tree not arrowed by its Cartesian product with a clique

**Written proof with exact Python checks.** [Yamaan Attwa, *Ramsey Non-equivalence of Trees*, §4, Question 20](https://arxiv.org/pdf/2612.20314v1#page=7) asks whether every tree $T$ on $t\geq 4$ vertices must occur in one color in every red/blue edge coloring of $T\square K_{t-1}$.

**No.** Take five paths of length four sharing one endpoint. At each of the five other endpoints, attach five leaves. The resulting tree has 46 vertices. In the specified coloring of its product with $K_{45}$, blue cannot accommodate a matching in the non-leaf subtree, and red has too few suitable positions for the five hubs and their neighbors. This excludes even non-induced copies. No minimum-order claim is made.

- [Construction and proof](paper.tex)
- [Source, scope and verification notes](AUDIT.md)
- [Standalone structural checker](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12 and assertions enabled. It checks the 2,070-vertex product, the edge partition, the matching and degree, distance and capacity obstructions. It also exhibits a red copy under a modified coloring and checks that the obstruction test rejects this modification. It does not enumerate all embeddings or replace the written proof.

Build the paper with Tectonic 0.17.0 and the same TeX bundle:

```sh
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
tectonic --untrusted paper.tex
```

Attwa introduced the host and asked the question. The construction, proof and checks were prepared with AI assistance (GPT-6.3 Astra High).
