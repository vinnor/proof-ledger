# A lobster with packing colouring gap four

**Written counterexample with exact Python checks.** A 90-vertex tree disproves the proposed bound of three. Its packing chromatic number is eight; deleting the middle path vertex reduces it to four. No deletion reduces it further.

[Proof (TeX)](paper.tex) · [Exact checks](verify.py) · [Audit notes](AUDIT.md)

## Question

Batoul Tarhini and Didem Gözüpek, [*On the Packing Coloring Gap of Graphs*](https://arxiv.org/pdf/2605.16680v2#page=20), arXiv:2605.16680v2, Definition 1 and §7, Problem 1 (pp. 20–21), ask whether every lobster with $c_T\le 1$ has $\mu_p(T)\le 3$.

A lobster is a tree with a path $P$ within distance two of every vertex. The parameter $c_T$ is the maximum, over vertices of $P$, of the number of their neighbours outside $P$ having degree at least four in the tree. For the palette $1,\ldots,k$, equal colours $i$ require distance **strictly greater** than $i$. The least such palette bound is $\chi_p$. The gap $\mu_p$ is the largest decrease of $\chi_p$ under one vertex deletion. Distances are recomputed after deletion, with infinite distance across components.

## Why the construction works

Take a path $v_0,\ldots,v_4$ and a new neighbour $h$ of $v_2$. Give each of $v_1,h,v_3$ seven pendant leaves. Give each even-indexed path vertex seven arms, each a new centre with two leaves. Only $h$ is an off-path neighbour of degree at least four. This remains true for every central path: such a path must contain both endpoints of the displayed path.

With seven colours, at each even vertex one arm must have centre colour 1 and leaf colours 2 and 3, forcing the even vertex to use a colour above 3. Each of $v_1,h,v_3$ must avoid 1 and 3. Distance three from a 2-leaf permits colour 2, but their mutual distance two lets **at most one** use it. Hence at least five of the six core vertices need distinct colours above 3, with only four available.

The [proof](paper.tex) gives matching colourings before and after the middle deletion. For any deletion, at least one endpoint and its arms survive, preventing a three-colouring. This settles Problem 1 only; it does not establish a universal upper bound of four.

## Reproduce

Run in this directory with Python 3.10+ (standard library, without optimization):

```sh
python3 verify.py
```

The script checks every central path (484, counting reversals once) and both full colourings. A local projection leaves 2,704 seven-colour assignments on the six core vertices, none compatible with all core distances. A separate tree dynamic program checks both lower bounds, including every one of the 90 deletions. It does not search for a smallest counterexample or formalize the proof in Lean.

Compile the manuscript with pdfLaTeX, twice for references. The fixed timestamp is optional and makes the build reproducible with the same TeX distribution:

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

## Contributions

An AI-assisted investigation proposed saturating the path vertices with small arms. Building on that idea, ChatGPT (GPT-6.2) supplied the 90-vertex construction and a drop of four at the middle vertex. The subsequent proof established the exact maximum over all deletions using two disjoint endpoint subtrees. No priority claim is made.
