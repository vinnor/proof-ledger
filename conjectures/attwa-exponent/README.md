# A strict gap for the diagonal Ramsey co-criticality exponent

**Written result with exact Python checks.** The answer to [Attwa, Bishnoi, Fabian and Spiegel, Question 1](https://arxiv.org/pdf/2612.23273v1#page=23) is yes. Join two terminals by seven paths of length two and one of length six, all internally disjoint. The resulting graph $H$ is 2-edge-connected and satisfies

$$
\alpha(H,H) \ge 20/139 > 1/7 = 1/\rho(H).
$$

The proof counts pairs with seven common neighbors in one avoiding color class. It neither determines the exact exponent for this graph nor addresses the separate cycle question.

- [Written proof](paper.tex)
- [Scope, sources and checks](AUDIT.md)
- [Exact Python checks](verify.py)

Run `python3 -I -B -S verify.py` with Python 3.12 or newer. The program checks the target, edge deletions, powers and finite instances of the auxiliary graph argument. It does not prove the bounds for arbitrary graph orders.

To reproduce the PDF with Tectonic 0.17.0 and its v33 bundle, in a clean directory containing the manuscript run:

```sh
export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 TZ=UTC
tectonic --untrusted paper.tex
```
