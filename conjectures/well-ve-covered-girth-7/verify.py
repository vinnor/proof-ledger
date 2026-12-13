"""Exact sanity checks for Büyükçolak–Kuenzel Conjecture 5.6.
Run with Python 3.12+, no packages. Not a proof over unbounded graphs.
"""
from collections import Counter, deque
from itertools import combinations, product


def graph(n, edges):
    A = [set() for _ in range(n)]
    for a, b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        A[a].add(b)
        A[b].add(a)
    return A


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def girth(A):
    n = len(A)
    best = n + 1
    for s in range(n):
        dist, par = {s: 0}, {s: None}
        Q = deque([s])
        while Q:
            a = Q.popleft()
            for b in A[a]:
                if b not in dist:
                    dist[b], par[b] = dist[a] + 1, a
                    Q.append(b)
                elif par[a] != b and par[b] != a:
                    best = min(best, dist[a] + dist[b] + 1)
        assert len(dist) == n
    return best


def independent(A, D=frozenset(), start=0):
    yield D
    for i in range(start, len(A)):
        if not A[i] & D:
            yield from independent(A, D | {i}, i + 1)


def spectrum(A):
    # Direct edge test independent of private-open-neighbor criterion.
    cover = [A[i] | A[j] for i, ns in enumerate(A) for j in ns if i < j]

    def ved(S):
        return all(not e.isdisjoint(S) for e in cover)

    hist = Counter()
    for D in independent(A):
        holes = {v for v, ns in enumerate(A) if v not in D and not ns & D}
        assert ved(D) == all(not A[v] & holes for v in holes)
        if ved(D):
            direct = all(not ved(D - {v}) for v in D)
            private = all(any(A[p] & D == {v} for p in A[v]) for v in D)
            assert direct == private
            if direct:
                hist[len(D)] += 1
    return dict(sorted(hist.items()))


def controls():
    for n, expected in [(7, {2: 7}), (9, {3: 21})]:
        A = graph(n, cycle(n))
        H = spectrum(A)
        print('cycle', n, H)
        assert H == expected and girth(A) == n
    # A connected cubic graph of girth seven.
    A = graph(24, cycle(24) + [(i, (i + (12, 7, -7)[i % 3]) % 24)
                               for i in range(24)])
    assert set(map(len, A)) == {3} and girth(A) == 7
    H = spectrum(A)
    print('cubic girth seven', H)
    assert H == {5: 32, 6: 528, 7: 304, 8: 26}
    # Lower girth cannot just be ignored.
    K = graph(6, product(range(3), range(3, 6)))
    assert girth(K) == 4 and spectrum(K) == {1: 6}
    # Explicit two-cycles-through-a-common-center exchange from Part I:
    A = graph(13, cycle(7) + [(0, 7)] + [(i, i+1) for i in range(7, 12)]
              + [(12, 0)])
    for D in ({2, 5, 8, 11}, {0, 3, 9}):
        assert all(not A[v] & D for v in D)
        assert all((ns | A[b]) & D for ns in A for b in ns)
        assert all(any(A[p] & D == {v} for p in A[v]) for v in D)
    # The singleton/partner-change template, vertices in order:
    # z,a,e,s,c,g,b,p,v,q,r,t,d,y
    A = graph(14, cycle(7) + [(0,7),(7,8),(8,9),(9,3),(8,10),(10,11),
                               (11,12),(12,13),(13,5)])
    assert girth(A) == 7
    for D, Z in [({2,5,8,12},{0}), ({2,5,8,11},{0}), ({0,3,10,13},set())]:
        assert all(not A[v] & D for v in D)
        assert {v for v in range(14) if v not in D and not A[v] & D} == Z


def arm_tests():
    # Block ports are 0,...,size-1. The outer joined ports are 'root'.
    # For every pair, both joining endpoints must not be uncovered,
    # new centers must be independent, and each arm keeps a private x_i.
    def legal(root, links, choices):
        for i, j in combinations(range(len(root)), 2):
            if (i, j) not in links:
                continue
            a, b = links[i, j]
            if choices[i] == a and choices[j] == b:
                return False
            if a == root[i] and choices[j] == b:
                return False
            if b == root[j] and choices[i] == a:
                return False
            if a not in (root[i], choices[i]) and b not in (root[j], choices[j]):
                return False
        return all(a != b for a,b in zip(root, choices))

    count = 0
    for m, n in product(range(3, 7), repeat=2):
        for a, b in product(range(m), range(n)):
            if (a, b) == (0,0):
                continue
            pairs = [(p, q) for p,q in product(range(1,m), range(1,n))
                     if legal((0,0), {(0,1):(a,b)}, (p,q))]
            assert pairs
            for p,q in product(range(1,m), range(1,n)):
                rule = (q != b if not a else p != a if not b
                        else (p == a) != (q == b))
                assert rule == ((p,q) in pairs)
                count += 1
    # d: a=0,b=1; e: x=0,z=1,r=2; f: y=0,t=1,w=2.
    links = {(0,1):(0,0), (0,2):(1,0), (1,2):(0,1)}
    assert legal((1,1,2), links, (0,2,1))   # L=b
    assert legal((0,1,2), links, (1,2,1))   # L=a
    assert not legal((0,1,2), links, (1,0,1)) # private or independence loss
    assert not legal((1,1,2), links, (0,2,0))
    # d;k,e, with U=0,W=2 and r=2,z=1. Joining edge U-r.
    assert legal((0,0), {(0,1):(0,2)}, (2,1))
    assert not legal((0,0), {(0,1):(0,2)}, (2,2))
    # Only two types of hits can be shared across pair tests: one outer
    # arm and a central port. Enumerate all assignments to the three ports.
    for u, v, w in product(range(3), repeat=3):
        images = (u,v,w)
        for hit in range(3):
            for central in range(3):
                pairs = [(a,b) for a,b in combinations(range(3),2)
                         if central in (a,b) and
                         len({hit, images[a], images[b]}) == 3]
                if len(pairs) >= 2:
                    assert len(pairs) == 2
                    others = [a for a in range(3) if a != central]
                    assert images[others[0]] == images[others[1]]
    print('pair compatibility assignments', count)


if __name__ == '__main__':
    controls()
    arm_tests()
    print('PASS')
