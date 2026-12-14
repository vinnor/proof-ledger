# Erdős #556 — The Bondy–Erdős bound for three-colour Ramsey numbers of cycles

[Read the manuscript (PDF)](erdos-556.pdf) · [TeX source](erdos-556.tex) · [Original problem](https://www.erdosproblems.com/556)

**Proposed written proof · 14 December 2026.** We propose that for every integer $n \ge 4$, every three-colouring of the edges of $K_{4n-3}$ contains a monochromatic cycle of length exactly $n$. For odd $n \ge 5$ this would give equality. For even $n$ the claim is an upper bound.

## Verification status

The first review of this manuscript was inconclusive. The structural reductions and some finite computations in Appendices B–H still need independent checking. The scripts below cover selected calculations only. In particular, they do not reproduce every enumeration in COLLAR, PAIRS, PAN, PAN20, ROBUST, FIVE-BUDGET and FOUR-PATH. Review of prior work is ongoing.

Lean formalisation is in progress and will follow separately. A passing CI run for this version covers executable checks, not the full theorem.

## Reproduce the checks

Run from this directory with Python 3.12 or later. Both scripts use only the standard library.

    python -I -B verify.py
    python -I -B check-six-orders.py

The [arithmetic checks](verify.py) cover boundary, insertion, weighted path and core estimates. The [SIX check](check-six-orders.py) tests 35,419 instances across six parameter sets in Appendix F. The last row deliberately weakens the hypotheses to (3, 1, 3). Two failing instances and four uncovered pairs are expected for that negative control.

## Reading

Start with the theorem on p. 1 and the case table on p. 2. Sections 2 and 3 explain the principal counting arguments and the scope of the numerical checks. The eight appendices contain the case analysis. The numbered equations in the appendices are local to the named argument.

## Rebuild

Use a current Tectonic distribution with the bundled fonts in their original directory. The initial run may fetch TeX packages. No private repository access is needed.

    tectonic -X compile --untrusted erdos-556.tex

Alternatively use XeLaTeX with shell escape disabled. Run until the cross-references settle. The bundled DejaVu fonts and their licence are in fonts/.
