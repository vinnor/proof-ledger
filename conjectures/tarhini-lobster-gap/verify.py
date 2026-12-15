"""Exact finite checks for Tarhini and Gozupek's Problem 1.

Python 3.10+; standard library only. Run without optimization.
"""
from collections import deque
from functools import cache
from itertools import combinations, combinations_with_replacement, product

P = tuple(range(5))
H = 5
A, B = (0, 2, 4), (1, H, 3)
core = P + (H,)


def build():
    g = {v: set() for v in core}

    def edge(u, v):
        g[u].add(v)
        g[v].add(u)

    def child(u):
        v = len(g)
        g[v] = set()
        edge(u, v)
        return v

    for v in P[:-1]:
        edge(v, v+1)
    edge(2, H)
    fans = {v: [child(v) for _ in range(7)] for v in B}
    arms = {v: [] for v in A}
    for v in A:
        for _ in range(7):
            a = child(v)
            arms[v].append((a, child(a), child(a)))
    return g, fans, arms


def bfs(g, deleted=None):
    D = {}  # Missing entry in a row denotes infinite distance.
    for s in g:
        if s == deleted:
            continue
        row = D[s] = {s: 0}
        todo = deque([s])
        while todo:
            u = todo.popleft()
            for v in g[u]:
                if v != deleted and v not in row:
                    row[v] = row[u]+1
                    todo.append(v)
    return D


def valid(D, c, k):
    return (c.keys() == D.keys() and all(type(i) is int and 1 <= i <= k for i in c.values())
            and all(u == v or c[u] != c[v] or d > c[u]
                    for u in D for v, d in D[u].items()))


def upper(fans, arms, cut):
    c = {0: 4, 1: 2, 3: 2, 4: 4, H: 2} if cut else dict(enumerate((4,5,6,7,8,2)))
    for leaves in fans.values():
        c.update(dict.fromkeys(leaves, 1))
    for u, group in arms.items():
        for a, b, d in group:
            c.update({a: 2, b: 1, d: 1} if cut and u == 2 else {a: 1, b: 2, d: 3})
    return c


def fits(D, vertices, t):
    return all(t[i] != t[j] or D[vertices[i]][vertices[j]] > t[i]
               for i, j in combinations(range(len(t)), 2))


def project(D, x, y, group, k):
    """Necessary list of colour pairs on x and a neighbour y.
    Test all local assignments for x,y and one arm. Across arms,
    retain conflicts of >=4 anywhere or >=2 on two centres.
    Other inter-arm constraints can only shrink the answer.
    """
    for a, b in combinations(group, 2):
        assert D[a[0]][b[0]] == 2
        assert max(D[u][v] for u in a for v in b) <= 4
    for a in group:
        vertices = (x, y) + a
        assert [D[u][v] for u,v in combinations(vertices, 2)] == [
            1,1,2,2, 2,3,3, 1,1, 2]
    # Same distance table on every arm; masks may not intersect.
    choices = {}
    for t in product(range(1, k+1), repeat=5):
        if fits(D, vertices, t):
            mask = 0
            for j in (2,3,4):
                if t[j] >= 4 or (j == 2 and t[j] >= 2):
                    mask |= 1 << t[j]
            choices.setdefault(t[:2], set()).add(mask)
    result = set()
    for pair, masks in choices.items():
        partial = {0}
        for _ in group:
            partial = {a | b for a in partial for b in masks if not (a & b)}
        if partial:
            result.add(pair)
    return result


def lower(D, fans, arms):
    for v, leaves in fans.items():
        assert all(D[v][u] == 1 for u in leaves)
        assert all(D[u][w] == 2 for u,w in combinations(leaves, 2))
        assert len(leaves) > len(range(2, 8))  # v cannot be 1
    rel = {(x,y): project(D, x, y, arms[x], 7)
           for x,y in ((0,1), (4,3), (2,1), (2,H), (2,3))}
    tested = 0
    for t in product(range(1, 8), repeat=6):
        if any(t[v] == 1 for v in B):
            continue
        if all((t[x], t[y]) in pairs for (x,y), pairs in rel.items()):
            tested += 1
            assert not fits(D, core, t), t
    assert tested == 2704
    print('7-colour core tuples after projections:', tested, '; survivors: 0')
    # Disjoint intact 3-colouring obstructions after any one deletion.
    # Use the first centre as y, omitting its two leaves in the test.
    ends = []
    for x in (0,4):
        ends.append({x} | {v for arm in arms[x] for v in arm})
        assert not project(D, x, arms[x][0][0], arms[x][1:], 3)
    assert ends[0].isdisjoint(ends[1])


def check_paths(g, D):
    """Check all unoriented paths, including singletons, by tree geodesics."""
    assert all(v not in g[v] and all(v in g[u] for u in g[v]) for v in g)
    assert [len(g[v]) for v in core] == [8, 9, 10, 9, 8, 8]
    # The caller has already checked connectivity and |E| = |V|-1.
    central = diameters = 0
    diameter = max(max(row.values()) for row in D.values())
    for u, v in combinations_with_replacement(g, 2):
        # For a tree the excess d(u,w)+d(w,v)-d(u,v) is twice d(w,uv).
        excess = {w: D[u][w]+D[w][v]-D[u][v] for w in g}
        if max(excess.values()) > 4:
            assert D[u][v] < diameter
            continue
        path = {w for w in g if excess[w] == 0}
        assert set(P) <= path and H not in path
        counts = [sum(len(g[w]) >= 4 for w in g[x]-path) for x in path]
        assert sum(counts) == max(counts) == 1
        central += 1
        diameters += D[u][v] == diameter
    assert (central, diameters, diameter) == (484, 196, 8)
    print('Central paths:', central, '; diameters:', diameters)


def messages(g, k):
    """Exact feasible profiles on each side of a cut edge of a tree.

    For the component at u when the edge u--parent is cut, record the
    nearest distance to each colour i, truncated at i+1. That cap also
    represents absence. With parent=None, use the entire tree.
    """
    caps = tuple(range(2, k+2))
    one = {caps[:j] + (0,) + caps[j+1:] for j in range(k)}

    @cache
    def profiles(u, parent):
        states = one
        for v in sorted(g[u]):
            if v == parent:
                continue
            # Raise distances in the incoming profile to distances from u.
            incoming = {tuple(min(cap, d+1) for cap, d in zip(caps, child))
                        for child in profiles(v, u)}
            # Every new cross path passes through u. For each colour i,
            # the shortest such path must have length at least i+1.
            states = {tuple(map(min, left, right))
                      for left in states for right in incoming
                      if all(a+b >= cap for a, b, cap in zip(left, right, caps))}
        return states

    return profiles


def after_deletion(g, profiles, v):
    # T-v is the disjoint union of the components at its neighbours.
    return all(profiles(u, v) for u in g[v])


def test_messages():
    # Compare the profile algorithm with explicit colourings on small trees,
    # including all deletions, a singleton, the path on four vertices and
    # a three-leaf star. Full and pruned component colourings are distinct.
    for parents in ((), (0,), (0, 1, 2), (0, 0, 0), (0, 1, 2, 2)):
        g = {i: set() for i in range(len(parents)+1)}
        for v, u in enumerate(parents, 1):
            g[v].add(u)
            g[u].add(v)
        for k in range(1, 4):
            profiles = messages(g, k)
            for cut in (None, *g):
                D = bfs(g, cut)
                brute = any(valid(D, dict(zip(D, t)), k)
                            for t in product(range(1, k+1), repeat=len(D)))
                actual = (bool(profiles(0, None)) if cut is None
                          else after_deletion(g, profiles, cut))
                assert brute == actual, (parents, k, cut)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    g, fans, arms = build()
    D, E = bfs(g), bfs(g, 2)
    assert len(g) == len(D[0]) == 90 and sum(map(len,g.values())) == 178
    assert all(i+1 in g[i] for i in P[:-1])
    assert max(min(D[v][u] for u in P) for v in g) == 2
    assert [sum(len(g[v]) >= 4 for v in g[u]-set(P)) for u in P] == [0,0,1,0,0]
    check_paths(g, D)
    components = {frozenset(row) for row in E.values()}
    assert sorted(map(len, components)) == [3]*7 + [8, 30, 30]
    c, e = upper(fans, arms, False), upper(fans, arms, True)
    assert valid(D, c, 8) and valid(E, e, 4)
    # Distance 3 allows colour 2 but distance 2 does not.
    b = arms[2][0][1]
    assert D[H][b] == 3 and c[H] == c[b] == 2
    assert D[1][H] == 2 and not valid(D, c | {1: 2}, 8)
    assert D[0][4] == 4 and 4 not in E[0]
    assert not valid(D, c | {4: 4}, 8)
    assert not valid(E, e | {0: 3}, 4)
    assert not valid(E, e | {2: 1}, 4)
    a = arms[2][0][0]
    assert D[a][b] == 1 and not valid(D, c | {b: 1}, 8)
    assert D[H][arms[2][0][2]] == 3 and not valid(D, c | {H: 3}, 8)
    assert not valid(E, e | {H: 5}, 4) and not valid(E, {v: e[v] for v in e if v != H}, 4)
    assert not valid(E, e | {H: 0}, 4) and not valid(E, e | {H: 2.5}, 4)
    lower(D, fans, arms)
    test_messages()
    assert not messages(g, 7)(2, None)
    assert after_deletion(g, messages(g, 4), 2)
    three = messages(g, 3)
    assert all(not after_deletion(g, three, v) for v in g)
    print('Tree DP: no 7-colouring; all 90 single deletions exclude 3 colours')
    print('PASS: order 90, c_T=1, chi_p=8, chi_p(T-v_2)=4, gap=4')


if __name__ == '__main__':
    main()
