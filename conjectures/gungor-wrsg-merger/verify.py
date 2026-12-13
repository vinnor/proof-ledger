"""Exact checks."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import comb


def check(ok):
    if not ok:
        raise AssertionError("exact control failed")


def merge(G, j=1, k=2):
    # Each group is (size, draw weight); label zero is never merged.
    check(0 < j < k < len(G))
    a, w = G[j]
    b, v = G[k]
    return [g for h, g in enumerate(G) if h not in (j, k)] + [
        (a + b, Q(a*w + b*v, a + b))]


def dp(G, n):
    """Tagged-label probability. Recurse even after a hit to check all fills."""
    check(0 <= n <= sum(a for a, w in G) and all(a > 0 and w > 0 for a, w in G))
    C = Counter(G[1:])
    types = [G[0], *C]

    @cache
    def p(r, counts):
        if r == 0:
            return Q(1 - counts[0])
        Z = Q(0)
        total = Q(0)
        for h, ((a, w), c) in enumerate(zip(types, counts)):
            if c and a <= r:
                rest = counts[:h] + (c-1,) + counts[h+1:]
                Z += c*w
                total += c*w*p(r-a, rest)
        if not Z:
            raise ValueError("positive residual with no fit")
        return total/Z

    return p(n, (1, *C.values()))


def positions(s, b, n):
    """Independent: enumerate all singleton positions (equal group weights)."""
    total = hits = 0
    for H in combinations(range(b+s), s):
        left = n
        for h in range(b+s):
            a = 1 if h in H else 2
            if a <= left:
                left -= a
                hits += (a == 1)
        check(left == 0)
        total += 1
    check(total == comb(b+s, s))
    return Q(hits, total*s)


def orders(G, n):
    """Independent: enumerate every full labeled order with its WRS likelihood."""
    hits = mass = Q(0)
    for order in permutations(range(len(G))):
        W = sum(w for a, w in G)
        left = n
        hit = False
        prob = Q(1)
        for h in order:
            a, w = G[h]
            prob *= Q(w, W)
            W -= w
            if a <= left:
                left -= a
                hit |= h == 0
        check(left == 0)
        mass += prob
        if hit:
            hits += prob
    check(mass == 1)
    return hits


def tail(M, s, u, k):
    return Q(sum(comb(u, h)*comb(M-u, s-h) for h in range(k, s+1)), comb(M, s))


def family(s, b, n):
    G = [(1, 1)]*s + [(2, 1)]*b
    A, B = dp(G, n), dp(merge(G), n)
    if b+s <= 22:
        check(A == positions(s, b, n))
        check(B == positions(s-2, b+1, n))
    if b+s <= 7:
        check(A == orders(G, n))
        check(B == orders(merge(G), n))
    return A, B


def main():
    # Primary parity obstruction. The gap is not a vanishing rounding error.
    for m in range(1, 51):
        A, B = family(3, 3*m, 2*m+1)
        H = tail(3*m+3, 3, m+1, 2)
        check(A == (1 + 2*H)/3 and B == 1 and B-A > Q(2, 5))
        if m == 1:
            check((A, B) == (Q(7, 15), 1))
    # Even-capacity variant, including both rare and common sampling.
    for a, b in [(1, 5), (1, 3), (1, 2), (2, 3), (4, 5)]:
        for m in range(2, 14):
            t = a*m
            M = b*m+2
            A, B = family(4, b*m-2, 2*t)
            check(A == (tail(M, 4, t, 1) + tail(M, 4, t+1, 3))/2)
            check(B == tail(M-1, 2, t, 1))
            check(0 < A < B < 1)
    # Positive control: the paper's all-singleton, equal-weight example.
    for N in range(3, 22):
        for n in range(1, N-1):
            G = [(1, 1)]*N
            A = dp(G, n)
            B = dp(merge(G), n)
            check(A == Q(n, N))
            check(B - A == Q(2*(N-n), N*(N-1)*(N-2)))
            if N <= 7:
                check(A == orders(G, n) and B == orders(merge(G), n))
    # Unequal sizes AND weights: sum and unweighted mean both give wrong results.
    G = [(1, 1), (1, 2), (2, 5), (1, 3), (1, 1), (1, 4)]
    L = merge(G)
    check(L[-1] == (3, Q(4)))
    for V in [G, L]:
        check(dp(V, 3) == orders(V, 3))
    check((dp(G, 3), dp(L, 3)) == (Q(10167, 49280), Q(41, 104)))
    for wrong in [7, Q(7, 2)]:
        check(dp(L[:-1] + [(3, wrong)], 3) != dp(L, 3))
    # A genuinely impossible fill must be rejected, not treated as a miss.
    try:
        dp([(2, 1)]*3, 3)
    except ValueError as exc:
        check(str(exc) == "positive residual with no fit")
    else:
        raise AssertionError("accepted a stranded path")
    print("PASS: odd 50; even 60; singleton 190; weighted merger and failure controls.")


if __name__ == "__main__":
    main()
