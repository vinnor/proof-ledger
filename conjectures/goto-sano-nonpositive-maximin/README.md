# Exact nonpositive maximin values for multipartite fashion games

**Written proof with Python checks.** Consider a finite simple complete multipartite graph with at least three nonempty parts, excluding cocktail-party graphs (all parts of size two). For every number of actions $k\ge2$ and every assignment of conformist and rebel types, if the optimal minimum utility is nonpositive, the test in the paper determines whether it is $0$, $-1$, or $-2$. This answers the first question in [Goto–Sano, §4, printed p. 11](https://arxiv.org/pdf/2612.25267v1#page=11).

The test uses at most eight action labels for feasibility at thresholds $0$ and $-1$. It combines partwise subset capacities through an explicit Hall test and polynomial coefficient. The objective is the best minimum individual utility over all profiles, not Nash equilibrium. The result does not classify positive values or make a complexity claim for binary-encoded part counts.

- [Paper source](paper.tex) gives the rule, proof, and attribution.
- [Verification notes](AUDIT.md) describe the checks and their limits.
- Run `python3 -B verify.py` without arguments and with assertions enabled. It compares both Hall thresholds with exhaustive direct optima on small games; the paper proves the result for the entire stated class.
