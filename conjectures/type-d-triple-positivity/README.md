# Mixed-alphabet triple Schubert positivity in type D

**Result.** For every three finitely supported even signed permutations, the stable type-D triple Schubert coefficient of Matthew J. Samuel's Conjecture 1.2 has a nonnegative integral presentation in the forms `y_a + y_b` (distinct indices, `a < b`) and `y_i - z_j`. Both factors use the same symmetric and flag variables; their separate parameter alphabets remain algebraically independent. No restriction is placed on the middle Schubert class.

[Written proof](paper.tex) · [Review and attribution](AUDIT.md) · [Finite exact checks](verify.py)

The proof realizes the coefficient as the class of an effective cycle on a linear space whose torus weights are precisely the permitted forms. It does not give a combinatorial multiplication formula, settle the distinct B/C conjecture, or assert a quantum or K-theoretic analogue.

Source: [Samuel, *Triple Schubert calculus in classical Lie types*, (1.1), Conjecture 1.2 and §2.1](https://arxiv.org/html/2612.17693v1). For the stable representatives see [Ikeda, Mihalcea and Naruse](https://arxiv.org/abs/0810.1348); for the earlier general refined Graham positivity theorem and type-A application see [Gao and Xiong](https://arxiv.org/abs/2506.09421).

Run `python3 -I -B verify.py` for the finite, exact-arithmetic regression suite. The general theorem is established by the written proof, not by numerical sampling or a Lean formalization.
