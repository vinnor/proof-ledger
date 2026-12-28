# The unique real zero of the odd tatami residual

**Written proof with exact Python checks.** For every odd order `n ≥ 3`, the Erickson–Ruskey residual polynomial `P_n` has exactly one real zero. It is simple, lies in `(−1, −1/2]`, and strictly decreases from one odd order to the next. The endpoint `−1/2` occurs only at order 3. This proves [Conjecture 2(b), p. 20](https://arxiv.org/pdf/1304.0070#page=20), not an assertion about all roots of the numerator or any other clause.

[The proof](paper.tex) pairs neighboring summands in the odd horizontal-domino enumerator and divides by a positive middle product. The resulting function crosses zero once. A barrier compares the zeros at successive orders for every index `m ≥ 601`, with `n = 2m+1`. An exact finite certificate gives the first 600 comparisons.

[Erickson’s prior results](https://alejandroerickson.com/mysterious-polynomial/) already give root existence and confinement, and exact computations in a finite initial range. The point here is **all-order uniqueness and strict ordering**, not the first observation of these roots or a new Lean proof. See the [audit and attribution](AUDIT.md).

**Reproduce:** run `python3 -I -B verify.py` with unoptimized Python 3. The standard-library checker validates 600 explicit dyadic separators by outward-rounded integer arithmetic on the original numerator, compares 35 enclosures with an exact rational convolution, rejects nonseparators and checks the two tail constants. No network, solver, floating point or third-party packages enter verification. The infinite-range lemmas are proved in the manuscript, not by extrapolating these checks.
