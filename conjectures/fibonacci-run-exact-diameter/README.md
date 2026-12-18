# The exact diameter of Fibonacci-run graphs

Written result with Python checks. This answers [Wei–Yang, Question 4.8 (arXiv v1, p. 19)](https://arxiv.org/pdf/2401.14610v1#page=19) by a polynomial-time recurrence for the intrinsic diameter $D(n)$ for every $n\ge 0$. The graph has $n$ free binary coordinates. Admissibility tests each word after appending two fixed zeros, and edges flip just one free coordinate. A separate proof shows $n-D(n)=\Theta(n^{1/3})$. These are an exact algorithmic determination and an asymptotic order, not a closed form, leading coefficient, or extremizer classification.

[Paper](paper.tex) · [Scope and checks](AUDIT.md)

Run `python3 -B verify.py`. The checker rejects optimized Python and missing or reordered dimensions and witness lengths. The default run reproduces the published diameter series through dimension 30, checks the pairwise metric by exhaustive induced-graph BFS through dimension 11, and checks 967 witness lengths: every padded length from 64 through 1024 and six larger lengths listed in the checker. The finite witness check uses $10t+10$, where $t=\lfloor N^{1/3}\rfloor$; the separate analytic proof gives the sharper $6t+2$. These checks are not an all-dimension proof or independent review of this version.

Wei–Yang introduced distance barriers, used them to improve diameter lower bounds, and disproved the earlier conjectured formula. The manuscript derives its matching formula directly and credits earlier alternating-block and repeated-barrier constructions. The diameter of the cyclic associated Mersenne graph is a different result.
