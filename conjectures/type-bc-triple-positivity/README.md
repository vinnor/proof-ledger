# Independent-alphabet triple Schubert positivity in types B and C

**Result.** [Samuel's Conjecture 1.1](https://arxiv.org/html/2612.17693v1#S1.Thmconjecture1) holds for every triple of finitely supported signed permutations in each of types B and C. Multiply two stable double Schubert classes with shared flag and symmetric variables but independent coefficient alphabets `y` and `z`, then expand in the `y`-basis. Every coefficient can be written as a finite sum of products of `y_a` and `y_i - z_j` with nonnegative integer coefficients. The statement uses each type's own integral normalization and places no restriction on the second factor.

[Written proof](paper.tex) · [Review and attribution](AUDIT.md) · [Finite exact Python checks](verify.py)

The proof realizes the coefficient as a proper pushforward of an effective cycle. An ordered product of root subgroups works even where the type-B short-root factors do not commute. The factor of two on the type-C end root is retained, rather than deriving the type-B assertion by division. This proves positivity, not a new Pieri formula or a cancellation-free combinatorial rule; [type D](https://github.com/vinnor/proof-ledger/pull/60) is a separate theorem.

Run `python3 -I -B verify.py` for finite checks: all tangent configurations through head rank four, every rank-two triple at four exact parameter settings, and controls that detect missing weights, incorrect block exchange, and identification of the two type normalizations. The all-ranks statement is established by the written proof, not by these evaluations or by a proof assistant.
