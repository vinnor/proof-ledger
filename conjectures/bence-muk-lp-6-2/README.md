# A multiscale obstruction to the pair-inequality LP

**Written counterexample with exact Python checks.** The answer to Daniel-Antoniu Bence-Muk’s [Question 6.2](https://arxiv.org/pdf/2612.17085v1#page=7) is **no**. For $n=3r+1$, the fractional optimum divided by $\binom nr$ tends to $2/3$, whereas the proposed two-star value divided by $\binom nr$ tends to $5/9$.

[Written proof (TeX)](paper.tex) · [Exact checks](verify.py) · [Audit and scope](AUDIT.md)

## Which relaxation?

The source is [*The Erdős Matching Conjecture for families with no three pairwise disjoint edges: the cases r = 4, 5 and 6*](https://arxiv.org/abs/2612.17085v1), §§2, 4 and 6. The question asks whether the optimum is $\binom nr-\binom{n-2}r$ for **every integer $r\ge2$**. It uses all four families of inequalities in Lemma 4.1, including the pair inequalities, and one real variable in $[0,1]$ per $r$-set.

For every $r\ge4^{600000}$ the proof gives an explicit rational vector whose sum exceeds the proposed value by more than $\frac{29}{1500}\binom nr$. It does not identify the first failing rank. This is **not** a counterexample to the integer Erdős Matching Conjecture.

## Why pair inequalities do not suffice

Give weight $2/3$ to a set if it passes two tests on its initial segments, and zero otherwise. At prefix lengths $4^j$, measure the excess of three times the prefix count over the length, divided by $2^j$. The positive and negative parts are averaged separately. A pair constraint forces the second set’s average negative part to be at least twice the first set’s average positive part. The thresholds prevent both sets from passing. Yet, because dependence between distant scales decays geometrically, almost every set passes when the number of scales grows sufficiently slowly with rank.

## Reproduce

Run `python3 verify.py` with Python 3.10+ (standard library, no optimization). The checker validates scalar inequalities, enumerates all LP rows on two small test grids for $r=2,3,4$, and tests a rank-seven pair that breaks a one-sided version. It does not enumerate the large witness, compute LP optima, prove the concentration argument or formalize the result in Lean.

To reproduce the manuscript with the same pdfLaTeX installation:

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

## Contributions

Bence-Muk introduced the pair inequalities and posed the question. An AI-assisted investigation developed the multiscale construction, the quantitative density proof and the initial rational checks. A separate mathematical review tested the disjoint-triple and pair conditions. The accompanying checker also reproduces that review’s two-scale negative control. No claim of priority is made.
