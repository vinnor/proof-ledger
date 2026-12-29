# Audit: minimum avoidance by two consecutive patterns

## Source and prior methods

Brian Nakamura, [*Computational Approaches to Consecutive Pattern Avoidance in Permutations*](https://arxiv.org/abs/1102.2480v1), §1 (contiguous occurrences defined by reduction), §5 p. 12 (Conjecture 4). The journal version (PU.M.A. 22 (2011), 253–268) labels the assertion Conjecture 5.4, printed p. 267; Nakamura’s [2013 dissertation](https://sites.math.rutgers.edu/~zeilberg/Theses/BrianNakamuraThesis.pdf), §2.6, printed p. 32, labels it Conjecture 11. The prescribed pair at length 6 is exactly `{123465, 123564}`. It must have no more avoiders than **every** two-element subset of the same symmetric group for **every** host length. Ties are allowed. The competitor has two distinct patterns; it may share one with the prescribed pair.

The suffix/prefix overlap test is part of Nakamura’s §§2.1 and 2.3. The cluster method for marked occurrences is due to Goulden and Jackson (J. London Math. Soc. (2) 20 (1979), 567–576); Nakamura gives the permutation application in §2. The counting factor used here is not new: A. Khoroshkin and B. Shapiro, [*Using Homological Duality in Consecutive Pattern Avoidance*](https://arxiv.org/pdf/1009.5308v1#page=8), §3, p. 8, Lemma 3.2 and equations (3.3)–(3.4) already give the pivot binomial for monotone collections. Both of our families have only length-one overlaps and all their prefixes of length one are 1. In (3.3) take two marks (q=2), pattern length l=6, overlap length k′=1, host length n=11, and terminal overlap maximum m=b. If the second pattern is fixed, the remaining one-mark count is 1, so the factor binom(11−b,6−b) counts each ordered pair of hits, mixed or repeated; allowing either successor doubles the first-pattern factor. The self-contained derivation below is a specialization of this existing count.

S. Elizalde, [*The Most and the Least Avoided Consecutive Patterns*](https://arxiv.org/pdf/1203.1636v1#page=12), §3, the displayed formula for d₂ after Lemma 3.1, and Proposition 3.5/Table 2, gives the analogous singleton count f(1,b) for repeated non-overlapping patterns. At length six, it yields 6 for b=5 and 21 for b=4. This singleton comparison is not a theorem about the optimal pair. The present contribution is the specific competing pair and exact strict finite reversal of the proposed minimum, not the overlap or cluster machinery.

The [Sellitto agent report](https://isitsolved.com/journal/2611.00476/a-counterexample-to-nakamuras-conjecture-on-the-maximal-pair) (IIS 2611.00476 and related 2611.00531v2; [Palomar PALOMAR-2026-11-30-000016](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-30-000016)) concerns Conjecture 3, the maximum pair, at k=5 and n=8 with a gap of +1. It addresses a different extremum and is not used as a proof input. No historical priority claim is made.

## Mathematical check

Only starts 1 and 6 can hit simultaneously in either family. The potential length-four overlap goes from 123564 to 134265, which are not members of the same family. Both patterns at one start cannot occur. For a fixed pair of hits the last rank of the first pattern is the global value of their shared position, because the second pattern starts with its minimum. Choosing the values larger than the pivot that belong to the left window leaves no other freedom. Thus labeled single hits contribute 665,280 in either family, and the pair corrections are respectively 54 and 24. The proof does not rely on a numerical search.

## Independent counts and controls

An independent mathematical check counted by appending ranks rather than shuffling the pivot chains. The accompanying implementation similarly keeps only the last five absolute ranks in the growing permutation and the total hits, and tests the order of the newest window. The multiplicities in the table sum to 11! in each row, as the program checks at every length against the corresponding factorial.

| Family | Zero hits | One hit | Two hits |
| --- | ---: | ---: | ---: |
| B | 39,251,574 | 665,172 | 54 |
| D | 39,251,544 | 665,232 | 24 |

The standalone script performs both the rank-insertion count and the overlap calculation from the patterns. For lengths 5, 6 and 7 it checks the rank-insertion histograms against full direct enumeration. It rejects a pair with an extra overlap, duplicate patterns, equality and reversal of the strict witness ordering. Its length-11 computation aggregates states; it does not loop over all 11! hosts. A separate direct lexicographic replay did enumerate the 39,916,800 hosts and obtained the same two zero-hit counts. Running the standalone Python check took about three seconds in one local run; timings vary.

This is a written counterexample with exact finite checks, not a formal proof assistant certificate, a determination of the optimal pair, or a statement about eventual behavior. The universal claim fails at one admissible instance; neither maximum conjecture is tested.
