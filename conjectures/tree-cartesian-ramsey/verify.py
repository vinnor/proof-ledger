"""Exact structural certificate for the 46-vertex tree in Attwa Q20.
Run: python3 verify.py (Python 3.12+, stdlib only, assertions enabled).
"""
from collections import deque
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O")

A, J = range(5), range(45)
root = 0

def arm(i, depth):
    return 1 + 4 * i + depth - 1

def hub(i):
    return arm(i, 4)

def leaf(i, m):
    return 21 + 5 * i + m

T = {v: set() for v in range(46)}
def join(g, a, b):
    assert a != b and b not in g[a]
    g[a].add(b)
    g[b].add(a)

for i in A:
    last = root
    for h in range(1, 5):
        join(T, last, arm(i, h))
        last = arm(i, h)
    for m in A:
        join(T, last, leaf(i, m))

def distances(g, source, limit=None):
    d, queue = {source: 0}, deque([source])
    while queue:
        a = queue.popleft()
        if d[a] == limit:
            continue
        for b in g[a]:
            if b not in d:
                d[b] = d[a] + 1
                queue.append(b)
    return d

def edges(g):
    return {(u, v) for u in g for v in g[u] if u < v}

def components(g, deleted=frozenset()):
    left = set(g) - deleted
    while left:
        s = left.pop()
        todo, component = [s], {s}
        while todo:
            a = todo.pop()
            for b in g[a] & left:
                left.remove(b)
                todo.append(b)
                component.add(b)
        yield component

N = len(T)
assert N == 46 and len(edges(T)) == N - 1 and len(distances(T, root)) == N
core = {x for x in T if len(T[x]) >= 2}
hubs = {hub(i) for i in A}
assert len(core) == 21 and {x for x in T if len(T[x]) >= 6} == hubs
assert all(len(T[h] - core) == 5 for h in hubs)
# The paths between hubs have length 8 and cover the core.
hd = {h: distances(T, h) for h in hubs}
assert all(hd[h][root] == 4 for h in hubs)
assert all(hd[h][k] == 8 for h, k in combinations(hubs, 2))
assert {x for x in T if any(hd[h][x] + hd[k][x] == 8
                           for h, k in combinations(hubs, 2))} == core
M = {(arm(i, j), arm(i, j + 1)) for i in A for j in (1, 3)}
assert M <= edges(T) and len(M) == 10
assert len({v for e in M for v in e if v in core}) == 2 * len(M)

def color(holes):
    R, B = ({x: set() for x in product(T, J)} for _ in range(2))
    for u in T:
        for j, k in combinations(J, 2):
            red = u not in core or (u in hubs and not ({j, k} & holes[u]))
            join(R if red else B, (u, j), (u, k))
    for u, v in edges(T):
        for j in J:
            join(R if u in core and v in core else B, (u, j), (v, j))
    return R, B

def verify(holes):
    R, B = color(holes)
    # Independent reconstruction of all adjacencies from Cartesian definition.
    for (u, j) in R:
        want = {(v, j) for v in T[u]} | {(u, k) for k in J if k != j}
        assert R[u, j].isdisjoint(B[u, j])
        assert R[u, j] | B[u, j] == want

    for C in components(B):
        if len(C) < N:
            continue
        # A copy of the core must lie among vertices of degree >= 2.
        D = {v for v in C if len(B[v]) >= 2}
        cover = {(h, j) for h in hubs for j in holes[h]} & D
        assert len(cover) < len(M) and all(B[v] & D <= cover for v in D - cover)

    K = {h: {(h, j) for j in J if j not in holes[h]} for h in hubs}
    heavy = set.union(*K.values())
    big = [C for C in components(R) if len(C) >= N]
    assert len(big) == 1
    C = big[0]
    assert heavy == {v for v in C if len(R[v]) >= 6}
    # In each radius-four ball meeting two or more cliques, count all
    # eligible hub images, allowing multiple images per clique.
    for v in C:
        ball = distances(R, v, 4).keys()
        hits = [len(ball & Q) for Q in K.values()]
        if sum(n > 0 for n in hits) >= 2:
            assert sum(hits) < 5, "mixed-clique obstruction fails"

    # Paths between hubs in a single clique cannot leave it within 8 steps:
    # first reaching another clique costs >=8; without another clique each
    # outside component has at most one edge back to this clique.
    for Q in K.values():
        for v in Q:
            assert Q - {v} <= R[v] and len(R[v] - Q) <= 1
            assert not (distances(R, v, 7).keys() & (heavy - Q))
        for U in components(R, heavy):
            assert sum(len(R[u] & Q) for u in U) <= 1
        assert len(core) + sum(len(T[h] - core) - 1 for h in hubs) > len(Q)
    return len(edges(R)), len(edges(B))

if __name__ == "__main__":
    holes = {hub(i): set(range(9 * i, 9 * i + 9)) for i in A}
    assert all(len(S) == 9 for S in holes.values())
    assert set.union(*holes.values()) == set(J)
    r, b = verify(holes)
    assert (r, b) == (28800, 18765)
    print(f"PASS: t={N}, vertices={N*(N-1)}, red={r}, blue={b}.")
    # Falsification control: move a single omitted column into a previous
    # block, so column 44 is in every red clique. Embed all of T explicitly.
    altered = {h: set(S) for h, S in holes.items()}
    altered[hub(4)].remove(44)
    altered[hub(4)].add(0)
    red, _ = color(altered)
    f = {x: (x, 44) for x in core}
    for i in A:
        available = sorted(set(J) - altered[hub(i)] - {44})
        for m in A:
            f[leaf(i, m)] = (hub(i), available[m])
    assert len(set(f.values())) == N and all(f[u] in red[f[v]] for u, v in edges(T))
    try:
        verify(altered)
    except AssertionError as e:
        assert str(e) == "mixed-clique obstruction fails"
    else:
        raise AssertionError("accepted a coloring containing an explicit red tree")
    print("PASS: perturbed coloring has an explicit red copy and is rejected.")
