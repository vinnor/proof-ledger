# Hamiltonian cycles in Fibonacci-run graphs

**Proved. Written proof with exact Python checks.** This answers the nontrivial
positive case in [Ömer Eğecioğlu and Vesna Iršič, *Fibonacci-run graphs I:
Basic properties*, §9, p. 81](https://sites.cs.ucsb.edu/~omer/DOWNLOADABLE/Fibonacci-run_Graphs_I_21.pdf#page=12).

For every integer $k\ge1$, set $n=3k+1$. The vertices of $R_n$ are the $n$-bit
words $w$ for which every maximal run of ones in $w00$ is followed by a
strictly longer run of zeros. Two vertices are adjacent if their words differ
in exactly one bit. Then $R_n$ has a Hamiltonian cycle: the cyclic listing
visits each admissible word once and changes exactly one bit, including at
the wraparound.

The [proof](paper.tex) first partitions the words into blocks with known
one-bit spanning paths. Twenty routing tables splice those paths; four
repeatable strips and the distance and connectivity arguments in the paper
cover the unbounded range. The two-vertex graph $R_1$ is excluded. The
negative result for the other residue classes is Lemma 9.1 of the original
paper, not a new claim here.

Run the standalone [checker](verify.py) with Python 3.10+ and the standard
library, without optimization:

```sh
python3 -B verify.py
```

The checker verifies the embedded tables and bounded transfer conditions,
including the wraparound in three small expanded cycles. The written
distance and connectivity arguments are what extend the finite certificate to
all stated dimensions. This is not a Lean formalization. See the
[scope, credits and audit](AUDIT.md).
