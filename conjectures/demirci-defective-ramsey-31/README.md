# A common step for defective Ramsey numbers in perfect graphs

**Proved · Written proof with exact Python checks.** This is not a Lean formalization.

**Source.** Yunus Emre Demirci, Tınaz Ekim and Mehmet Akif Yıldız, *Defective Ramsey Numbers and Defective Cocolorings in Some Subclasses of Perfect Graphs*, §3, Conjecture 3.1 ([preprint, p. 10](https://arxiv.org/pdf/2107.12031v1#page=10); [Graphs and Combinatorics 39, article 18 (2023)](https://doi.org/10.1007/s00373-023-02612-4)).

For each integer $j\ge1$, write $R(j)=R^{\mathrm{PG}}_1(4,j)$ for the least order at which every finite simple perfect graph contains either four vertices inducing minimum degree at least two or $j$ vertices inducing maximum degree at most one. The question asks for **one fixed integer** $\ell\ge3$ satisfying

$$R(j+\ell)\le R(j)+3\ell\qquad\text{for every integer }j\ge1.$$

Every sufficiently large factorial $\ell=m!$ works. We do not specify a cutoff, give new exact Ramsey values or address a different conjecture for bipartite hosts.

## Proof idea

Forbidding the dense four-set forbids every four-cycle, even with chords. In this class a sparse set of size $q$ whose closed neighborhood costs at most $3q$ can be removed and added back to a sparse set in the remainder. A bad factorial step would prevent packing many such sets of any fixed size. A surplus bound, separator decomposition and local structural results for perfect graphs then force a sparse fraction of at least $4/9-o(1)$. An explicit incidence graph gives a conflicting upper limit of $3/7$ along the alleged counterexamples.

## Files and reproduction

- [paper.tex](paper.tex) gives the argument, including the structural reduction and the hub-deleted wheel proof.
- [AUDIT.md](AUDIT.md) records source alignment, prior work, review points and the boundary of the computational checks.
- [verify.py](verify.py) needs only Python 3.12+ and its standard library. From this folder run `python3 -IBS verify.py`. It enumerates labeled graphs through order six, computes the sparse maximum in the 21-vertex incidence example and checks bounded arithmetic and rejection cases. It does not prove the structural, limiting or uniform-step arguments.

For the paper use pdfLaTeX with AMS packages, geometry and hyperref. In a clean directory containing only the TeX source, run:

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

**Contributions.** The research system was designed and directed by vinnor. GPT-6.3 Astra agents developed and checked the argument, including a separate derivation of the wheel separation, and prepared the exposition and finite checks.
