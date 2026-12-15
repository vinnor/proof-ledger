# The Nikolov–Rafailov powered-distance conjecture

For every integer n ≥ 3, a set of n distinct points in the Euclidean plane has constant sum of (2n−2)-th powers of distances on a circle of positive radius if and only if it is a regular n-gon with the same center. There is no containment hypothesis. This is the unshifted, single-testing-circle statement; no assertion is made for shifted powers or general dimensions.

The original statement also has a degenerate two-point case: the two points must be antipodal about the testing center, as shown by expanding their squared distances. The main proof is for polygons with n ≥ 3.

[Shmalo, Theorem 1.2](https://doi.org/10.5281/zenodo.24787840), proves the shifted rigidity statement for every shift H ≥ 0 through n = 18 and for every n when a·b ≤ R² + H for each norm a strictly smaller than the maximum b (testing radius R). At H = 0 this includes the closed testing disk and some regimes with b > R. [Khandhawit](https://arxiv.org/abs/2612.15239v1) independently obtains overlapping results, including the disk case, and proves unrestricted unshifted rigidity through n = 606.

The proof establishes Khandhawit's paired scalar test for all n ≥ 3 directly. Neither the failure of the one-sided scalar test from n = 19 nor the failure of the coefficient and logarithmic-generator matrix criteria at n = 607 is a counterexample to this paired scalar inequality or to rigidity.

- [Proof and references](paper.tex)
- [Independent-check boundary, source pins, and reproduction](AUDIT.md)
- [Exact Python verifier](verify.py)

Run `python3 -I -B verify.py` with Python 3.12 or newer. Build with `tectonic -C --untrusted --keep-logs paper.tex` (or two passes of pdfLaTeX). The exact script checks the finite arithmetic in the proof; it does not formalize the complete theorem.
