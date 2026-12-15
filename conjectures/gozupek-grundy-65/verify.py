"""Exact finite checks for the greedy criterion of Problem 6.5.

Python 3.10+; the mathematical proof is in paper.tex. No input is required.
"""
from functools import cache
from itertools import combinations, permutations


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    a = [0] * n
    for v, w in edges:
        assert 0 <= v < n and 0 <= w < n and v != w
        a[v] |= 1 << w
        a[w] |= 1 << v
    return tuple(a)


def distances(a):  # Floyd-Warshall, independent of pattern generation
    n = len(a)
    d = [[0 if i == j else 1 if a[i] >> j & 1 else n + 1
          for j in range(n)] for i in range(n)]
    for w in range(n):
        for i in range(n):
            for j in range(n):
                via = d[i][w] + d[w][j]
                if via < d[i][j]:
                    d[i][j] = via
    return d


def greedy(d, order, table=None):
    # Direct least available color; test every prior vertex.
    colors = []
    for v in order:
        blocked = {c for w, c in colors if d[v][w] <= c}
        c = 1
        while c in blocked:
            c += 1
        colors.append((v, c))
    if table is not None:
        P = sum(1 << v for v, c in colors if c == 2)
        A = sum(1 << v for v, c in colors if c == 1)
        table.setdefault(P, set()).add(A)
    return (max(c for v, c in colors),
            sum(c == 1 for v, c in colors), sum(c == 2 for v, c in colors))


def summary(stats):
    g = max(k for k, _, _ in stats)
    i = min(s for _, s, _ in stats)
    best = {(s, t) for k, s, t in stats if k == g}
    return all(s > i for s, _ in best), g, i, best


def patterns(a, table=None):
    # Implement the two tests independently: exact supports with
    # pruning, and a compressed pivot recursion avoiding the centers.
    n, inf = len(a), len(a) + 1
    V = (1 << n) - 1
    closed = [x | 1 << v for v, x in enumerate(a)]

    def ball(X):
        out = 0
        for v in vertices(X):
            out |= closed[v]
        return out

    def independent(X):
        return all(not (a[v] & X) for v in vertices(X))

    @cache
    def label(H, forbidden=0):
        if not H:
            return 0
        u = next(vertices(forbidden or H))
        ans = inf
        for v in vertices(H & closed[u] & ~forbidden):
            rest = H & ~closed[v]
            ans = min(ans, 1 + label(rest, forbidden & rest))
        return ans

    i = label(V)

    def packs(P, free):
        yield P
        while free:
            x = free & -free
            free ^= x
            yield from packs(P | x, free & ~ball(ball(x)))

    def supports(P, S):
        if not P:
            yield S
            return
        u = next(vertices(P))
        for v in vertices(a[u] & ~ball(S)):
            yield from supports(P ^ (1 << u), S | (1 << v))

    @cache
    def excess(S):
        return S.bit_count() + label(V & ~ball(S)) - i

    if table is not None:
        # The pivot label for every independent set, including the empty
        # one, against literal minimum extension by a dominating set.
        independent_sets = [S for S in range(V+1) if independent(S)]
        dominating = [S for S in independent_sets if ball(S) == V]
        assert i == min(x.bit_count() for x in dominating)
        literal = {S: min(A.bit_count() for A in dominating if A & S == S) - i
                   for S in independent_sets}
        assert all(excess(S) == literal[S] for S in independent_sets)
        forbidden_sets = {}
        for j in range(1, n+1):
            high = [S for S in independent_sets if literal[S] >= j]
            forbidden_sets[j] = [S for S in high
                                 if not any(T != S and T & S == T for T in high)]
            for S in independent_sets:
                contains = any(Q & S == Q for Q in forbidden_sets[j])
                assert contains == (excess(S) >= j)

    p = 0
    seen_centers = set()
    levels, compressed = {}, {}
    controls = set()
    for P in packs(0, V):
        if not P:
            continue
        t = P.bit_count()
        p = max(p, t)
        R = V & ~ball(ball(P))
        if not independent(R):
            assert table is None or P not in table
            controls.add('shadow edge')
            continue
        span = set(supports(P, R))
        if table is not None:
            # Check the whole fiber over every center set: every
            # independent dominating extension, including nonoptimal ones.
            expected = {A for A in range(V+1) if independent(A) and ball(A) == V
                        and any(A & S == S for S in span)}
            assert expected == table.get(P, set())
            if expected:
                seen_centers.add(P)
        if not span:
            controls.add('no independent transversal')
        if any(a[u] & a[v] for u, v in combinations(vertices(P), 2)):
            raise AssertionError('overlapping neighborhoods')
        if t >= 2 and any(a[w] & a[v] for u, v in combinations(vertices(P), 2)
                           for w in vertices(a[u])):
            controls.add('adjacent transversal choices')
        if R and span:
            controls.add('nonempty forced shadow')
        cost = label(V & ~ball(R), P)
        assert (cost == inf) == (not span)
        if span:
            e = R.bit_count() + cost - i
            assert e == min(map(excess, span))
            levels.setdefault(t, set()).update(span)
            compressed.setdefault(t, set()).add(e)
    assert table is None or seen_centers == table.keys()
    if table is not None:
        # Propagation of forbidden choices is essential even when they
        # cannot be taken: they still have to be dominated.
        for H in range(1 << n):
            available_sets = [A for A in independent_sets
                              if not (A & ~H) and not (H & ~ball(A))]
            U = H
            while True:
                target = min((A.bit_count() for A in available_sets
                              if not A & U), default=inf)
                assert label(H, U) == target
                if not U:
                    break
                U = (U - 1) & H
        assert p <= i

    pruned = {}
    for t, layer in levels.items():
        keep = []
        for S in sorted(layer, key=int.bit_count):
            if not any(Q & S == Q for Q in keep):
                keep.append(S)
        pruned[t] = set(map(excess, keep))
        if len(keep) < len(layer):
            controls.add('strict support inclusion')
        assert min(pruned[t]) == min(compressed[t])

    def test(catalogue):
        for b in range(2, p):
            blocked = all(0 not in catalogue.get(t, ()) for t in range(1, b+1))
            escape = any(x <= b - t for t in range(1, b)
                         for x in catalogue.get(t, ()))
            if blocked and escape:
                return True
        return False
    assert test(compressed) == test(pruned)
    if table is not None:
        # Evaluate literal containment on the unpruned support family.
        def bad(S, j):
            return any(B & S == B for B in forbidden_sets[j])

        accepted = any(
            all(bad(S, 1) for t in range(1, b+1) for S in levels.get(t, ()))
            and any(not bad(S, b-t+1) for t in range(1, b) for S in levels.get(t, ()))
            for b in range(2, p))
        assert accepted == test(pruned)
    label.cache_clear()
    excess.cache_clear()
    return test(pruned), i, controls


def small():
    # All simple graphs through order six, all orders, up to relabeling.
    count, trials, controls = 0, 0, set()
    for n in (4, 5, 6):
        E = list(combinations(range(n), 2))
        index = {edge: 1 << i for i, edge in enumerate(E)}
        orders = list(permutations(range(n)))
        seen = set()
        for m in range(1 << len(E)):
            if m in seen:
                continue
            edges = [E[j] for j in vertices(m)]
            a = graph(n, edges)
            d = distances(a)
            if max(map(max, d)) != 3:
                continue
            for perm in orders:
                seen.add(sum(index[tuple(sorted((perm[v], perm[w])))]
                             for v, w in edges))
            table = {}
            direct = summary({greedy(d, order, table) for order in orders})
            actual, i, flags = patterns(a, table)
            assert (actual, i) == (direct[0], direct[2]), (a, direct)
            if len(direct[3]) > 1:
                controls.add('tied optimal first sizes')
            controls.update(flags)
            count += 1
            trials += len(orders)
    print('small: representatives, orders, controls', count, trials, sorted(controls))
    assert (count, trials) == (49, 31584)
    assert {'strict support inclusion', 'shadow edge', 'no independent transversal', 'adjacent transversal choices',
            'nonempty forced shadow', 'tied optimal first sizes'} <= controls


def rows(H, k):
    m = len(H)
    def cell(r, j):
        return k + r * m + j
    edges = [(r, cell(r, j)) for r in range(k) for j in range(m)]
    edges += [(cell(r, j), cell(s, j)) for r, s in combinations(range(k), 2)
              for j in range(m)]
    edges += [(cell(0, j), cell(0, l)) for j in range(m)
              for l in vertices(H[j]) if j < l]
    return graph(k * (m+1), edges)


def canonical(d):
    # Enumerate every possible first class and second class via direct
    # blocking in the distance matrix, then actually replay Algorithm 1.
    # Sorting successful orders by color preserves the result: all
    # lower-color witnesses stay earlier and equal colors do not clash.
    # Vertices in colors >=3 are pairwise incompatible at those colors,
    # so their internal order cannot affect the three statistics.
    n = len(d)
    V = (1 << n) - 1
    reach = {c: [sum(1 << w for w in range(n) if d[v][w] <= c)
                 for v in range(n)] for c in (1, 2)}

    def blocks(free, selected, unblocked, c):
        if not unblocked:
            yield selected
            return
        if unblocked & ~free:
            for w in vertices(unblocked & ~free):
                if not reach[c][w] & free:
                    return
        while free:
            b = free & -free
            free ^= b
            away = ~reach[c][b.bit_length() - 1]
            yield from blocks(free & away, selected | b, unblocked & away, c)

    stats = set()
    for A in blocks(V, 0, V, 1):
        for P in blocks(V ^ A, 0, V ^ A, 2):
            order = [v for part in (A, P, V ^ A ^ P) for v in vertices(part)]
            result = greedy(d, order)
            assert result[1:] == (A.bit_count(), P.bit_count())
            stats.add(result)
    return summary(stats)


def boundary_tests():
    # The size restriction k >= m+2 cannot simply be discarded.
    H = graph(4, [(0, 1), (2, 3)])
    G = rows(H, 3)
    d = distances(G)
    assert max(map(max, d)) == 3
    assert canonical(d) == (False, 12, 3, {(3, 2), (4, 1)})
    assert patterns(G)[:2] == (False, 3)

    # An exception to the numerical equality (Problem 6.4) need not
    # satisfy Problem 6.5: the centre triple can be optimal.
    # The 15-vertex example from the companion Problem 6.4 entry.
    parts = [[[3 + 6*r + 2*i + b for b in range(2)] for i in range(3)]
             for r in range(2)]
    edges = [(u, v) for sets in parts for X, Y in combinations(sets, 2)
             for u in X for v in Y]
    edges += [(c, v) for r, sets in enumerate(parts) for i, X in enumerate(sets)
              for v in X for c in range(3) if (c != i) == bool(r)]
    F = graph(15, edges)
    d = distances(F)
    assert max(map(max, d)) == 3
    truth, g, i, best = canonical(d)
    assert not truth and (g, i) == (12, 3) and (3, 2) in best
    assert patterns(F)[:2] == (False, 3)
    print('Boundary checks: short row count and Problem 6.4 separation passed')


def row_tests():
    tests = [
        (1, [], False),
        (3, [(0, 1)], False),
        (4, [(0, 1), (2, 3)], True),
        (3, [(0, 1), (0, 2)], False),
    ]
    for m, edges, expected in tests:
        H = graph(m, edges)
        k = m + 2
        F = rows(H, k)
        d = distances(F)
        assert max(map(max, d)) == 3
        truth, g, i, best = canonical(d)
        ans, label, flags = patterns(F)
        assert ans == truth == expected and i == label == k
        if expected:
            assert best == {(k+1, 1)} and g == len(F)-k
        else:
            assert any(s == k for s, t in best)
            if m == 3 and len(edges) == 1:
                assert best == {(5,2), (6,1)}
        print('rows', m, edges, 'class', ans, 'Gamma', g, 'best', sorted(best))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions are required; do not use optimized Python.")
    small()
    row_tests()
    boundary_tests()
