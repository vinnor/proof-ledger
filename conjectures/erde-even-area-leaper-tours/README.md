# Closed leaper tours on large rectangles of even area

**Written proof with exact Python checks.** For every fixed pair of positive integers (a,b) with `gcd(a+b,a−b)=1`, there is a threshold depending only on that pair such that every rectangle with both sides above the threshold and at least one even side has a closed `(a,b)`-leaper tour. A tour is a single cycle visiting every cell exactly once. The height need not be even when the width is even.

**Original question:** Joshua Erde, [*Knight's Tours in Higher Dimensions*, §3, Conjecture 1 (PDF p. 6)](https://arxiv.org/pdf/1202.5548#page=6). Also [Erde, Bruno Golénia and Sylvain Golénia, Conjecture 5.6](https://doi.org/10.37236/2272) and [Beluhov, Conjecture E](https://arxiv.org/pdf/2104.13017v2#page=4). This result concerns boards in two dimensions, not Conjectures 2 or 3 and not a sharp size threshold.

**Construction:** Two types of elbow yield rectangular units of different widths at the same arbitrary large height. After merging cycles in the surrounding annulus, a known strip construction fills its hole. The two unit widths and strip width together cover all sufficiently large even widths. Beluhov's [The Second Leaper Theorem, Theorem 8](https://arxiv.org/abs/1706.08845) supplies a symmetry obstruction to internal elbow cycles. His [*Leaper Tours*, Theorem 1 and Lemmas 27–28](https://doi.org/10.19086/aic.2022.4) supply strips and western universal joints; that paper's Theorem 2 already proves the sufficiently large even-by-even case using the strip theorem and the previously established Willcocks square tours.

- [Full proof (LaTeX)](paper.tex)
- [Scope and audit notes](AUDIT.md)
- [Standalone integer checker](verify.py): run `python3 -B verify.py` without optimization. It builds and merges 20 annuli, checks possible hole and exterior ports, and tests width residues. Deleted-edge and illegal-move controls must fail. Neither these samples nor the source code certify the infinite theorem in a proof assistant.
