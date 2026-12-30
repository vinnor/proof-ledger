# The maximally avoided triple of consecutive patterns

**Written, computer-assisted proof with an exact Python certificate.** For every pattern length `k ≥ 3`, consider the increasing permutation and its two one-step cyclic rotations. No other three distinct length-`k` patterns leave more avoiding permutations at *any* host length. A hit must use consecutive positions, compared by relative order. Ties are allowed.

For example, at length three the reference set is `{123, 231, 312}`. At host length eight, 2,176 permutations avoid it, while 153 avoid `{123, 132, 321}`. This one comparison illustrates the theorem; it does not prove it.

The [paper](paper.tex) addresses Nakamura’s [Conjecture 5, §5, p. 12](https://arxiv.org/pdf/1102.2480v1#page=12) (journal version, *Pure Mathematics and Applications* 22 no. 2 (2011), 253–268, Conjecture 5.5, p. 267). It compares conditional first-hit probabilities. For short patterns a positive boundary transfer certifies a bound for every subsequent host length. Overlap counts and an exhaustive structural classification cover the remaining cases, including arbitrarily large pattern lengths.

Run `python3 -B verify.py` (Python 3.9 or later, standard library only, assertions enabled). The [checker](verify.py) evaluates the exact finite inequalities, censuses and direct controls supporting the written proof. Running it takes several minutes; a single `--section` is useful for inspection but is not a complete replay. See the [audit](AUDIT.md) for the coverage and limitations. This is not a Lean formalization or a claim of a unique maximizing triple.
