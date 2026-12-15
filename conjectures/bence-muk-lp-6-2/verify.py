"""Exact controls for the pair-inequality LP. The limit is proved in paper.tex."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def constants():
    # E[Y^k], and the coefficient 6 * C(t,2) of E[Y^2]^2
    # in E[(Y_1 + ... + Y_t)^4] for independent centred variables.
    moment = {k: Q(2**k + 2*(-1)**k, 3) for k in (1, 2, 4)}
    assert moment == {1: 0, 2: 2, 4: 6}
    for t in (4, 16, 64):
        fourth = t*moment[4] + 6*comb(t, 2)*moment[2]**2
        exact = [Q(comb(t, k)*2**(t-k), 3**t) for k in range(t+1)]
        assert sum(exact) == 1
        assert sum(p*(3*k-t)**4 for k, p in enumerate(exact)) == fourth
        assert fourth/t**2 == 12-Q(6, t)
    assert (Q(3, 8)+Q(1, 40))**2 < Q(1, 6)
    assert Q(1, 2) < (Q(3, 4)-Q(1, 40))**2
    m = 200_000
    variance = (2 + 4 * Q(1, 2)/(1-Q(1, 2))) / m
    assert 2*40**2*variance == Q(19200, m) == Q(12, 125)
    T = 4**m
    r = T**3
    n = 3*r+1
    # Clear denominators in (C(T,2)+T/3)/n < 1/(6T).
    assert 4 <= T <= n and (6*comb(T, 2)+2*T)*T < n
    bad = Q(19200, m) + Q(1, 24)
    assert bad == Q(413, 3000) < Q(1, 6)
    assert Q(2, 3)*(1-bad)-Q(5, 9) == Q(29, 1500)
    assert 5*(9*r+3)-9*(5*r+1) == 6
    print("Constants: bad fraction < 413/3000, normalized gap > 29/1500")


def parts(edge, times):
    w = [Q(3*sum(i < t for i in edge)-t, isqrt(t)) for t in times]
    return tuple(sum(max(sign*z, 0) for z in w)/len(times) for sign in (1, -1))


def scaled(plus, minus):
    return 2 if plus > Q(3, 8) and minus < Q(3, 4) else 0  # 3*x


def dominates(e, a):
    return all(i >= j for i, j in zip(e, a))


def rows(r, counts):
    n = 3*r+1
    edges = list(combinations(range(n), r))
    assert len(edges) == comb(n, r)
    stars = sum(e[0] <= 1 for e in edges)
    assert stars == len(edges)-comb(n-2, r)
    assert Q(stars, len(edges)) == Q(5*r+1, 9*r+3)
    # Both the first geometric scale and a denser square grid.
    grids = [(4,), tuple(i*i for i in range(1, isqrt(n)+1))]
    x = {e: tuple(scaled(*parts(e, g)) for g in grids) for e in edges}
    tau = tuple(range(2, 3*r, 3))
    # upper[a] has bit i iff edges[i] dominates a.
    upper = {}
    for a in edges:
        assert all(0 <= y <= 3 for y in x[a])
        if dominates(a, tau):
            assert not any(x[a])
        mask = 0
        for i, e in enumerate(edges):
            if dominates(e, a):
                assert all(u <= v for u, v in zip(x[e], x[a]))
                mask |= 1 << i
        upper[a] = mask
    disjoint = {e: tuple(combinations([v for v in range(n) if v not in e], r))
                for e in edges}
    triples = pairs = diagonal = 0
    for c in edges:
        witnessed = 0
        for a in disjoint[c]:
            free = [v for v in range(n) if v not in c and v not in a]
            for b in combinations(free, r):
                triples += 1
                assert all(u+v+w <= 6 for u, v, w in zip(x[a], x[b], x[c]))
                witnessed |= upper[a] & upper[b]
        # Compare the literal existential quantifier with the canonical test.
        beta = tuple(i for i in range(n) if i not in c)[1:2*r:2]
        assert witnessed == upper[beta]
        for i, e in enumerate(edges):
            if witnessed & (1 << i):
                pairs += 1
                diagonal += e == c
                assert all(u+v <= 3 for u, v in zip(x[e], x[c]))
    assert (triples, pairs, diagonal) == counts
    print(f"r={r}: {triples} triples; {pairs} ordered pair rows ({diagonal} diagonal)")


def controls():
    assert scaled(Q(3, 8), 0) == scaled(1, Q(3, 4)) == 0
    assert scaled(Q(1, 2), Q(1, 2)) == 2
    # A real violating pair at r=7 if only the positive test is used.
    c = tuple(range(4, 11))
    rest = [i for i in range(22) if i not in c]
    a, b = tuple(rest[:14:2]), tuple(rest[1:14:2])
    e = b
    assert all(len(s) == 7 for s in (a, b, c)) and len(set(a+b+c)) == 21
    assert dominates(e, a) and dominates(e, b)
    p, q = (parts(s, (4, 16)) for s in (e, c))
    assert p == (Q(1, 2), Q(1, 2)) and q == (Q(5, 8), 1)
    assert sum(2 for pos, _ in (p, q) if pos > Q(3, 8)) == 4 > 3
    assert scaled(*p) + scaled(*q) == 2 <= 3
    print("Strict boundaries and rank-seven negative control passed")


if __name__ == "__main__":
    constants()
    controls()
    rows(2, (630, 196, 7))
    rows(3, (16800, 4950, 30))
    rows(4, (450450, 143143, 143))
