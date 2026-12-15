# Recognizing almost well-covered graphs of girth at least six

**Yes.** A deterministic polynomial-time algorithm decides whether the largest and smallest inclusion-maximal independent sets differ in size by exactly one. This answers [Question 1, p. 14](https://arxiv.org/pdf/1708.04632v4#page=14) of Tınaz Ekim, Didem Gözüpek, Ademir Hujdurović and Martin Milanič, [DMTCS 20(2), 17 (2018)](https://doi.org/10.23638/DMTCS-20-2-17). The graph is finite, simple and undirected. Forests, disconnected graphs and 7-cycles are allowed.

**Written proof with Python checks**, not a formal verification. See the [manuscript](paper.tex), [verification notes](AUDIT.md) and [checker](verify.py).

## How the algorithm works

Remove isolated vertices and isolated edges. Set aside all leaves and their neighbors (supports). The proof bounds the order of each remaining component by a universal constant whenever the gap is at most one. A larger component therefore rules out a yes answer. On bounded components, only a bounded number of supports are needed to witness gap at least one or at least two. Test both thresholds and accept only the first without the second. The resulting polynomial has an enormous exponent.

## Reproduce

In this directory, with Python 3.10+ (standard library, assertions enabled) and a standard TeX Live installation:

```sh
python3 -B verify.py
export TZ=UTC SOURCE_DATE_EPOCH=1767225600 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

Expected output:

```text
labelled n<=6 by gap 0,1,>=2: [912, 1665, 755]
joint-hit checks: 36036
PASS: exact controls, not exhaustive proof of asymptotic lemmas
```

The checker compares two girth tests on all 33,868 labelled graphs through order six. On the 3,332 qualifying graphs and selected larger examples it compares each of the two support thresholds with the exact gap. It also tests a finite family of probability inequalities. It does not compute the universal cutoff, implement the polynomial algorithm for arbitrary inputs or prove its correctness.

## Credits

Ekim and coauthors posed the question and developed the bounded-witness method adapted here. The structural criterion is due to Finbow, Hartnell and Nowakowski. The proof, manuscript and tests were developed with OpenAI AI agents. The cited researchers are not being assigned authorship of this answer. No priority claim is made.
