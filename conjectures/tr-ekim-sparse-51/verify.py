"""Finite checks for Ekim, Erdem and Gimbel, Conjecture 5.1.

Run with Python 3.12 or newer, without -O. The proof is analytic.
"""
from collections import Counter
from itertools import combinations
from random import Random

if not __debug__:
    raise SystemExit("Please run without -O.")
checks = Counter()


def graph(n, edges):
    g = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n and y not in g[x]
        g[x].add(y)
        g[y].add(x)
    return g


def bip(a, b):
    return graph(a+b, ((x, y) for x in range(a) for y in range(a, a+b)))


def ok(g, W, k):
    # Direct induced-degree test via summing adjacency indicators.
    return all(sum(y in g[x] for y in W) <= k for x in W)


def tf(g):
    return all(not g[x] & g[y] for x in range(len(g)) for y in g[x])


def run(g, k, i):
    n = len(g)
    assert 2 <= i <= k and n == k+2*i-1 and tf(g)
    V = set(range(n))
    v = max(V, key=lambda x: len(g[x]))
    if len(g[v]) <= k:
        assert ok(g, set(range(k+i)), k)
        checks["low_degree"] += 1
        return "low_degree"
    A = set(sorted(g[v])[:k])
    B = V - A
    assert len(B) == 2*i-1 and ok(g, A, 0)

    def twice_edges(S):
        return sum(len(g[x] & S) for x in S)

    S = min((A | set(U) for U in combinations(sorted(B), i)), key=twice_edges)
    assert len(S) == k+i
    bad = {x for x in S if len(g[x] & S) > k}
    if not bad:
        assert ok(g, S, k)
        checks["minimizer"] += 1
        return "minimizer"
    assert bad <= S - A
    for y in bad:
        C = S - {y}
        R = V - C
        assert len(C) == k+i-1 and len(R) == i
        for z in R:
            assert twice_edges(C | {z}) >= twice_edges(S)
            assert len(g[z] & C) >= len(g[y] & C) >= k+1
        for x, z in combinations(R, 2):
            assert len(g[x] & g[z] & C) >= k+3-i and z not in g[x]
            checks["pairs_with_y" if y in (x, z) else "outside_pairs"] += 1
        assert ok(g, R, 0) and len(A | R) == k+i and ok(g, A | R, k)
    assert not ok(g, S, k)  # Edge minimization alone is insufficient.
    checks["exchange"] += 1
    return "exchange"


# Every labeled graph on 5 or 6 vertices; independently reject triangles.
for n, k, i, count in [(5, 2, 2, 388), (6, 3, 2, 5789)]:
    pairs = list(combinations(range(n), 2))
    found = 0
    for mask in range(1 << len(pairs)):
        g = graph(n, (e for j, e in enumerate(pairs) if mask >> j & 1))
        if any(y in g[x] and z in g[x] and z in g[y]
               for x, y, z in combinations(range(n), 3)):
            continue
        found += 1
        run(g, k, i)
        assert any(ok(g, W, k) for W in combinations(range(n), k+i))
    assert found == count
    checks["all_labelled"] += found

rng = Random(510051)
for k in range(2, 9):
    for i in range(2, k+1):
        n = k+2*i-1
        # Negative: every target-sized subset fails one order below.
        h = bip(i-1, k+i-1)
        assert len(h) == n-1 and tf(h)
        for W in combinations(range(n-1), k+i):
            assert not ok(h, W, k)
            checks["lower_subsets"] += 1
        # All parameter pairs, including i=k, exercise the repair branch.
        # The large-side anchor leaves i-1 large-side vertices outside it.
        assert run(bip(i, k+i-1), k, i) == "exchange"
        checks["forced_exchange"] += 1
        for a in range(1, n//2+1):
            run(bip(a, n-a), k, i)
        # Seeded triangle-free edge insertions, including nonbipartite graphs.
        for _ in range(12):
            pairs = list(combinations(range(n), 2))
            rng.shuffle(pairs)
            g = graph(n, [])
            for x, y in pairs:
                if not g[x] & g[y]:
                    g[x].add(y)
                    g[y].add(x)
            run(g, k, i)

# Negative: dropping triangle-freeness, even an independent anchor need
# not extend. In the join of a 2-set and a triangle any 4-set has degree 3.
g = graph(5, ((x, y) for x, y in combinations(range(5), 2) if y >= 2))
assert ok(g, {0, 1}, 0) and not tf(g)
assert not any(ok(g, S, 2) for S in combinations(range(5), 4))
# Negative: dropping i<=k, K_3,4 on 7 vertices fails for k=2 and i=3.
assert not any(ok(bip(3, 4), S, 2) for S in combinations(range(7), 5))
# Negative: at order eight, inserting one edge into K_{3,5} breaks
# one of the two kinds of pair in R. A is independent and S really
# minimizes the edge count among the extensions, yet no solution exists.
A = {3, 4, 5}
S = {0, 3, 4, 5, 6, 7}
R = {0, 1, 2}
for x, z in [(0, 1), (1, 2)]:
    g = bip(3, 5)
    g[x].add(z)
    g[z].add(x)
    assert not tf(g) and ok(g, A, 0)
    assert len(g[0] & S) == 5 and not ok(g, R, 0)
    assert sum(len(g[v] & S) for v in S) == 10
    for W in combinations(range(8), 6):
        assert not ok(g, W, 3)
        if A.issubset(W):
            assert sum(len(g[v] & set(W)) for v in W) >= 10

# Negative: without minimality, triangle-free graphs may have an
# edge in R, and the attempted repair may still have excessive degree.
A = {0, 1, 2}
S = A | {3, 4, 5}
R = {3, 6, 7}
for extra in [[(3, 6)], [(0, 6), (1, 6), (2, 6), (6, 7)]]:
    g = graph(8, [(0, 3), (1, 3), (2, 3), (3, 4)] + extra)
    assert tf(g) and ok(g, A, 0) and len(g[3] & S) == 4
    assert not ok(g, R, 0) and not ok(g, A | R, 3)
    assert ok(g, (S - {3}) | {7}, 0)

# A different extremal graph already known at i=k=3 (Theorem 3.7).
g = bip(2, 5)
g[0].remove(2)
g[2].remove(0)
assert tf(g) and not any(ok(g, W, 3) for W in combinations(range(7), 6))
assert checks["all_labelled"] == 6177
assert checks["lower_subsets"] == 111069 and checks["forced_exchange"] == 28
assert min(checks[x] for x in ("exchange", "low_degree", "minimizer",
                              "pairs_with_y", "outside_pairs")) > 0
print("PASS", dict(sorted(checks.items())), "six negative controls and nonuniqueness")
