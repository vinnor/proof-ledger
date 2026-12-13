"""Exact controls for GP 6.4 (last question). Python 3.12, stdlib.
"""
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions (do not use -O)")


def example(t):
    # Vertex order: centers, S_0,S_1,S_2, P_0,P_1,P_2 (zero-based).
    def group(i):
        return range(3 + i*t, 3 + (i+1)*t)

    edges = []
    for i in range(3):
        edges += [(i, v) for v in group(i)]
        for j in range(3):
            if i != j:
                edges += [(i, v) for v in group(3+j)]
    for offset in (0, 3):
        for i, j in combinations(range(3), 2):
            edges += [(u, v) for u in group(offset+i) for v in group(offset+j)]
    assert len(edges) == 9*t + 6*t*t
    return 3 + 6*t, edges


def distances(n, edges):
    adj = [[] for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n and y not in adj[x]
        adj[x].append(y)
        adj[y].append(x)
    D = []
    for r in range(n):
        d = [None]*n
        d[r] = 0
        queue = deque([r])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if d[w] is None:
                    d[w] = d[v] + 1
                    queue.append(w)
        assert None not in d
        D.append(d)
    assert max(map(max, D)) == 3
    return D


def maximal_packings(D, V, k):
    for m in range(1, len(V)+1):
        for X in combinations(sorted(V), m):
            if (all(D[u][v] > k for u, v in combinations(X, 2))
                    and all(any(D[u][v] <= k for u in X) for v in V)):
                yield X


def structural(D):
    V = set(range(len(D)))
    sets = list(maximal_packings(D, V, 1))
    i = min(map(len, sets))
    costs = [len(A)+len(B) for A in sets
             for B in maximal_packings(D, V.difference(A), 2)]
    return i, len(V)+2-min(costs), sets


def direct(D, order):
    # Literal first fit; no maximal-set characterization.
    assert sorted(order) == list(range(len(D)))
    colors = {}
    for v in order:
        blocked = {j for w, j in colors.items() if D[w][v] <= j}
        j = 1
        while j in blocked:
            j += 1
        colors[v] = j
    return tuple(colors.values())


def greedy_histogram(D):
    # Exact labelled orders. Each color >=3 contributes a new color.
    # Keep uncolored mask and, among it, vertices still eligible for 1, 2.
    n = len(D)
    universe = (1 << n)-1
    one, two = ([sum(1 << w for w, d in enumerate(row) if d <= i)
                 for row in D] for i in (1, 2))
    # Uncolored vertices with identical OPEN neighborhoods may be swapped
    # by an automorphism fixing the entire colored prefix.
    nb = [one[v] ^ (1 << v) for v in range(n)]
    twins = [sum(1 << w for w in range(n) if nb[w] == nb[v]) for v in range(n)]

    @cache
    def count(U, A, B):
        if not U:
            return (1,)
        result = [0]*(1 + U.bit_count())
        remaining = U
        while remaining:
            bit = remaining & -remaining
            v = bit.bit_length()-1
            copies = (remaining & twins[v]).bit_count()
            remaining &= ~twins[v]
            a, b, high = A, B, 0
            if A & bit:
                a &= ~one[v]
            elif B & bit:
                b &= ~two[v]
            else:
                high = 1
            for j, ways in enumerate(count(U ^ bit, a & ~bit, b & ~bit)):
                result[j+high] += copies * ways
        return tuple(result)

    hist = {j+2: k for j, k in enumerate(count(universe, universe, universe)) if k}
    count.cache_clear()
    assert sum(hist.values()) == factorial(n)
    return hist


def check(name, graph, expected, literal=False):
    D = distances(*graph)
    i, gamma, sets = structural(D)
    hist = greedy_histogram(D)
    if literal:
        assert hist == Counter(max(direct(D, p)) for p in permutations(range(len(D))))
    ecc = list(map(max, D))
    assert (min(ecc), i, gamma) == expected and max(hist) == gamma
    print(name, "radius/i/Gamma:", expected, "orders by colors:", hist)
    return D, sets, hist


def main():
    # Equality control; known diametrical exception; undoubled control.
    check("P4", (4, [(0, 1), (1, 2), (2, 3)]), (2, 2, 3), True)
    cube = (8, [(u, v) for u, v in combinations(range(8), 2)
                if (u ^ v).bit_count() == 1])
    check("cube", cube, (3, 2, 6), True)
    check("undoubled", example(1), (2, 2, 8), True)

    D, sets, hist = check("witness", example(2), (2, 3, 12))
    assert len(D) == 15 and list(map(max, D)) == [2]*3 + [3]*12
    assert [A for A in sets if len(A) == 3] == [(0, 1, 2)]
    assert {(u, v) for u, v in combinations(range(15), 2) if D[u][v] == 3} == {
        (s, p) for s in range(3, 9) for p in range(9, 15) if (s-3)//2 == (p-9)//2}
    prefix = [0, 1, 2, 3, 9]
    order = prefix + sorted(set(range(15)).difference(prefix))
    assert direct(D, order) == (1, 1, 1, 2, 2, *range(3, 13))
    assert hist == {10: 329792601600, 11: 841475174400, 12: 136406592000}
    print("PASS: Gamma=12 < 15-3+1=13")


if __name__ == "__main__":
    main()
