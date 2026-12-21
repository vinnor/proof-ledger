# Euler–Sombor extremizers at prescribed domination number

**Written result with exact Python checks.** For every feasible order, ordinary domination number, and cycle rank one or two, a recursive arithmetic construction returns both Euler–Sombor extrema among finite connected simple graphs. Tight transitions construct precisely all graphs attaining each value, up to isomorphism and possible repetitions. An empty terminal list detects infeasibility. This is an effective equality characterization, not a short list of named graph families.

[Manuscript](paper.tex) · [Audit and attribution](AUDIT.md) · [Python verifier](verify.py) · [Original Problem 5.1, p. 74](https://doi.org/10.61091/ars167-04)

Run `python3 -I -B verify.py` with standard-library Python 3.10 or newer. By default two independent algorithms compare feasible domination strata and both extremal values for orders 3 through 5. The checker does not certify the all-orders theorem or enumerate the equality families; their proof is in the manuscript. The circuit bound counts exact arithmetic/comparison gates, not bit operations or the time to output all extremizers.
