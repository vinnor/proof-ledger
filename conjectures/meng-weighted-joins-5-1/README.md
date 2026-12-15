# Bounded-run classification for complementary weighted joins

**Written result with exact Python checks.** For every pair of positive graph orders and every real weight `tau >= 0`, the paper gives the exact maximum and all maximizing pairs in [Meng–Zhang–Zhang, Problem 5.1](https://arxiv.org/html/2612.16427v1). At positive weight every maximizer is a threshold pair with at most 23 total creation runs. The finite algebraic rule retains all ties, including those at phase boundaries. At zero weight all pairs attain twice the square root of the product of the orders.

[He](https://doi.org/10.5281/zenodo.25146827) and the [public Omega discussion](https://github.com/the-omega-institute/trureturing/issues/43896#issuecomment-7667822231) give the strict Perron edge test and partial phase classifications. The contribution here is the quantitative run bound and the exact rule for all orders, weights and ties.

- [Written proof](paper.tex)
- [Verification and scope](AUDIT.md)

Run `python3 -I -B -S verify.py` with Python 3.12 and assertions enabled. The exact checker tests the two cloning signs, the small-mass inequality, and a negative control. It is not a phase-diagram compiler or a formal proof.
