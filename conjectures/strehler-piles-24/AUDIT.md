# Scope, sources, and verification

## Exact statement

[Strehler, arXiv:2612.11309v1, §§1 and 5](https://arxiv.org/pdf/2612.11309v1) defines a(n) as the fewest exchanges of one card from each of two adjacent piles that reverses the unordered doubled piles. Section 5 gives the lower bound 376 for n = 24 but no matching construction. The present certificate proves equality for that one value. It says nothing about n = 26 or whether the lower bound is attained for all sufficiently large n.

The source's move rule does not require both participating cards to get closer to their destinations at every move. For example, the first letter of the certificate exchanges the cards labeled 23 and 24 across boundary 23. The former moves one pile farther from its destination; the move is legal. Sorting a pile in notation is not a move.

## Prior work and contribution

- Peter Winkler posed the original puzzle and gave the pair-counting lower bound, as reported in [West's open-problem note](https://dwest.web.illinois.edu/regs/sortpair.html). The lower-bound proof is a sign-variation formulation of that count. [Strehler, Theorem 3](https://arxiv.org/pdf/2612.11309v1#page=2) gives a potential-function proof of the general bound.
- [Ito–Teruyama–Yoshida (2012)](https://doi.org/10.2201/NiiPi.2012.9.2) attain the bound at n = 2^k + 1 for nonnegative integers k; that family does not contain 24. Strehler proves other cases and reports exact computations. [OEIS A013927](https://oeis.org/A013927) lists consecutive terms through 23 and separately reports 25 and 27 in its December 11, 2026 revision, no. 43.
- The contribution is the explicit matching 376-exchange word, obtained by an AI-assisted search (GPT-6.3 Astra High). Neither exhaustiveness nor correctness of that search is required for the proof.

## Checks and limits

- The seven lines form a word of 376 ASCII letters. Concatenated without whitespace, its SHA-256 is `17b481bcbe430282be71d383f17f19ac10c346198aa096d173e4298c401889e2`.
- The standalone Python verifier reads that fixed word and replays the unordered piles, checking boundary ranges, distinct exchanged labels, and the final configuration. It separately checks a rank replay, including the three rank crossings at each exchange. The reflected word is a second positive control. Four altered words are rejected without filtering them by length first. All these checks use exact integer operations; neither the rank replay nor the controls are needed to derive the lower bound.
- This is written mathematics with a finite Python certificate, not a Lean formalization. The PDF is reproducible build output and not an additional package file.

## Independent review boundary

An independent check of the witness tracked all 48 physical cards and verified variation 2 for each of the 1,128 unordered pairs. That check concerned the witness and lower bound, not the final typesetting or priority.
