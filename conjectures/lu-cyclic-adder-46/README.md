# Cyclic difference matrices with an adder at multiples of nine

Written result with Python checks. For every odd integer v > 9 divisible by nine, the cyclic group of order v has four difference rows with a permutation adder on the last two rows. This answers [Xiao-Nan Lu, Problem 4.6, printed p. 12](https://arxiv.org/pdf/2612.20554v1#page=12).

[Paper](paper.tex): finite tiles for all orders 9p with p ≥ 5 coprime to six, explicit seed tables for 81 and 243, and subgroup composition. Lu already supplied 27 and 45. Neither the ordinary difference-matrix spectrum nor the existence of orthogonal arrays implies this result.

Run `python3 -B verify.py` (Python 3.8 or newer). The checker tests the identities used in cyclic concatenation, all row differences and the adder for 27, 81, 243 and 66 sample cofactors, and corrupted witnesses. These are arithmetic checks, not a formal proof of the general theorem.
