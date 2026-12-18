# The extremal generalized theta graph in the disk centered at one

**Written proof with Python checks.** For every fixed integer $k\ge9$, among ordinary chromatic polynomials of two-terminal graphs built from $k$ internally disjoint paths of arbitrary positive integral lengths, the maximum root distance from $1$ is largest for $K_{2,k}$. Strict inequality holds for every other length vector. The equality statement concerns the graph family, not a unique complex root. The original authors proved $3\le k\le8$.

Source: [Brown–Hickman–Sokal–Wagner, §6.1](https://arxiv.org/pdf/math/0012033v1#page=21), the fixed-arity extension of [Theorem 4.4](https://arxiv.org/pdf/math/0012033v1#page=13), not the broader series–parallel conjecture.

- [Written proof](paper.tex): analytic for $k\ge128$, with an exact arithmetic reduction for $9\le k\le127$ that has no path-length cutoff.
- [Verification and prior work](AUDIT.md).
- Run `python3 -B verify.py` without arguments and with assertions enabled (do not use `-O` or set `PYTHONOPTIMIZE`). The [checker](verify.py) requires all 119 arities in order and rejects optimized Python before replaying the finite certificate. The two safeguards leave the original certificate data and arithmetic unchanged. The checker does not validate the analytic proof for large arities or provide a formal verification.
