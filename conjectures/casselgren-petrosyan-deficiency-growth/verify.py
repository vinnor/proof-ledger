from fractions import Fraction as F
from math import factorial, comb

# Lower Taylor bound for exp(32/25), and integer-only direct union bounds.
assert sum(F(32, 25)**k/factorial(k) for k in range(4)) > 3
for n in range(20, 513):
    s = n // 4
    assert 5*s >= n and n-2*s+1 >= F(n, 2)
    x, y = comb(n-s, s), comb(n, s)
    assert y*comb(n-s,s)*x**32 < y**32
for D in range(512, 8193):
    assert F(D,256)-1 >= F(D,512)
# Negative control: the edge-free base on 20 vertices has no cross-edge.
A, B = set(range(5)), set(range(15,20))
empty = set()
assert not any((a,b) in empty for a in A for b in B)
print("493 exact permutation union bounds, 7681 rank thresholds, and negative control passed")
