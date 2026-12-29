# A counterexample to Nakamura’s minimum-pair conjecture

**Written result with exact Python checks.** Nakamura’s [Conjecture 4, §5, p. 12](https://arxiv.org/pdf/1102.2480v1#page=12) asks whether a specific pair of length-`k` consecutive patterns always leaves the fewest avoiding permutations of length `n`. At `k = 6`, the proposed pair is `B = {123465, 123564}`. For `n = 11`, replacing its second pattern by `134265` gives `D = {123465, 134265}`:

| Forbidden pair | Permutations avoiding both |
| --- | ---: |
| B | 39,251,574 |
| D | 39,251,544 |

The difference of 30 disproves the proposed minimum. The [proof](paper.tex) counts individual occurrences, then corrects the only possible simultaneous occurrences: windows starting at positions 1 and 6. No minimizing pair, smallest counterexample, asymptotic order, or conclusion about Conjectures 3 or 5 is claimed.

Run `python3 -B verify.py` (Python 3.8+, standard library only). The [checker](verify.py) compares the proof’s count with an exact rank-insertion count by hit multiplicity. It also compares with direct enumeration for lengths 5, 6 and 7 and rejects invalid controls. See the [audit](AUDIT.md) for methods, attributions, and limits.
