# The maximum meld count of a minimal full-sided wait

**Written result with an exact Python certificate.** In the unrestricted model of [Xue–Zhong, Conjecture 6.9](https://arxiv.org/html/2611.06944v2#S6), the largest meld count is 2 at order 1 and `floor(9n/2) - 3` for every order `n >= 2`. Each draw rank may use its own pair, and a minimal wait admits no nonempty meldable subtraction that preserves fullness. The result imposes no physical copy bound and does not count or classify all minimal waits.

The weighted-automaton certificate gives the sharp upper bound for all orders. The attaining words are from Xue and Zhong and were already proved minimal in [Luna Luteus's public formalization](https://github.com/sun123zxy/ninegates-lean4/pull/2); the checker verifies them by a separate argument.

- [Written proof](paper.tex)
- [Scope, credits and checks](AUDIT.md)
- [Exact checker](verify.py)
