#!/usr/bin/env python3
"""Packing-critical cacti of radius two and diameter four.
Finite controls for the written family theorem. Python 3.12, stdlib.
"""
from collections import Counter, deque
from functools import cache
from itertools import combinations_with_replacement as cwr, product

if not __debug__:
    raise RuntimeError("Run without -O: the certificate requires assertions")

# A branch = (core order, tuple of fan pairs in endpoint order).
Z = (0, 0)
BARE = (2, (Z,))
PLAIN = (3, (Z, Z))


def valid(bag):
    # Diameter four: two deep branches, or two decorated nonadjacent hubs.
    return (sum(r >= 4 or any(a != Z for a in sides) for r, sides in bag) >= 2
            or any(r >= 4 and Z not in sides for r, sides in bag))


def cap(bag):
    n = Counter(bag)
    if n[BARE] and n[BARE] + 2*n[PLAIN] > 3:
        return None
    counts = Counter()
    for r, sides in bag:
        if any(l and l+2*t > 3 for l, t in sides):
            return None
        counts[r, tuple(sorted((l, min(t, 7)) for l, t in sides))] += 1
    return tuple(b for b in sorted(counts) for _ in range(min(counts[b], 10)))


def marks(b):
    r, sides = b
    if b == BARE:
        yield ('omit', 0)
    if r >= 3:
        for i in range(r):
            yield ('open', i)
    for i, (l, t) in enumerate(sides):
        if l:
            yield ('leaf', i)
        if t:
            yield ('base', i)
            yield ('spoke', i)


# Arithmetic tables. No distances beyond 6 matter for the table infinity.
INF = 9


@cache
def atom(j):
    return {tuple(0 if a == i else INF for i in range(1, j+1)): int(a == 0)
            for a in range(j+1)}


@cache
def unit(j):
    return {(INF,)*j: 0}


def compatible(x, y, d):
    return all(u + v + d > a for a, (u, v) in enumerate(zip(x, y), 1))


def collect(tab, key, value):
    if value < tab.get(key, 10**9):
        tab[key] = value


def join(A, B):
    out = {}
    for x, a in A.items():
        for y, b in B.items():
            if compatible(x, y, 0):
                collect(out, tuple(map(min, x, y)), a+b)
    return out


def plug(j, r, cut, tables):
    # Attach profiles at core positions 1,...,r-1. Root 0 uncharged.
    def dist(u, v):
        if cut is None:
            return min(abs(u-v), r-abs(u-v))
        return abs((u-cut-1) % r - (v-cut-1) % r)
    out = {}
    for choices in product(*(tab.items() for tab in tables)):
        if all(compatible(x, choices[v-1][0], dist(u, v))
               for u, (x, _) in enumerate(choices, 1) for v in range(1, u)):
            key = tuple(min([INF]+[x[i]+dist(0, u)
                                    for u, (x, _) in enumerate(choices, 1)])
                        for i in range(j))
            collect(out, key, sum(a for _, a in choices))
    return out


@cache
def fan(j, pair, damage):
    l, t = pair
    l -= int(damage == 'leaf')
    t -= int(damage in ('base', 'spoke'))
    l += 2 * int(damage == 'base')
    tab = atom(j)
    for _ in range(l):
        tab = join(tab, plug(j, 2, None, [atom(j)]))
    for _ in range(t):
        tab = join(tab, plug(j, 3, None, [atom(j)]*2))
    if damage == 'spoke':
        tab = join(tab, plug(j, 3, 0, [atom(j)]*2))
    return tab


@cache
def branch(j, b, mark):
    r, sides = b
    typ, idx = mark
    if typ == 'omit':
        return unit(j)
    tabs = [atom(j)]*(r-1)
    for i, pair in enumerate(sides):
        damage = typ if typ in ('base', 'spoke', 'leaf') and idx == i else ''
        tabs[i*(r-2)] = fan(j, pair, damage)
    return plug(j, r, idx if typ == 'open' else None, tabs)


NONE = ('', -1)


@cache
def ordinary(j, bag):
    if not bag:
        return atom(j)
    # Balanced so even the largest capped vector needs little recursion.
    mid = len(bag)//2
    out = join(ordinary(j, bag[:mid]), branch(j, bag[mid], NONE))
    if mid+1 < len(bag):
        out = join(out, rootless(j, bag[mid+1:]))
    return out


@cache
def rootless(j, bag):
    if len(bag) == 1:
        return branch(j, bag[0], NONE)
    mid = len(bag)//2
    return join(rootless(j, bag[:mid]), rootless(j, bag[mid:]))


def test(bag):
    if not valid(bag):
        return False
    vec = cap(bag)
    if vec is None:
        return False
    k = 3 + min(ordinary(3, vec).values())
    if k == 3:
        return False
    for b in set(vec):
        i = vec.index(b)
        for m in marks(b):
            # Diameter bounds: branch cycle opened => at most r+2;
            # terminal spoke => at most 5; otherwise at most 4.
            bound = b[0]+2 if m[0]=='open' else 5 if m[0]=='spoke' else 4
            j = min(bound-1, k-1)
            rest = ordinary(j, vec[:i]+vec[i+1:])
            if min(join(rest, branch(j, b, m)).values()) > k-1-j:
                return False
    return True

# Independent exact oracle: build graphs, BFS anew, backtrack every label.
def graph(bag):
    n, edges = 1, []
    for r, sides in bag:
        cycle = [0]+list(range(n, n+r-1))
        n += r-1
        edges.extend(zip(cycle, cycle[1:]))
        if r > 2:
            edges.append((cycle[-1], 0))
        for u, (l, t) in zip((cycle[1], cycle[-1]), sides):
            for _ in range(l):
                edges.append((u, n))
                n += 1
            for _ in range(t):
                edges.extend([(u, n), (u, n+1), (n, n+1)])
                n += 2
    return n, edges


def distances(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    D = []
    for u in range(n):
        row, q = [n+1]*n, deque([u])
        row[u] = 0
        while q:
            i = q.popleft()
            for v in adj[i]:
                if row[v] == n+1:
                    row[v] = row[i]+1
                    q.append(v)
        D.append(row)
    return D


def exact(n, edges, cap3=False):
    D = distances(n, edges)
    order = sorted(range(n), key=lambda x: (sum(D[x]), -D[x].count(1)))
    labels = [0]*n
    def search(i, k):
        if i == n:
            return True
        v = order[i]
        for c in range(1, k+1):
            if all(labels[u] != c or ((not cap3 or c<=3) and D[u][v] > c) for u in order[:i]):
                labels[v] = c
                if search(i+1, k):
                    return True
        return False
    return next(k for k in range(1, n+1) if search(0, k))


def census(limit):
    fans = [(l, t) for l in range(limit) for t in range((limit-l+1)//2)]
    opts = []
    for r in range(2, 6):
        for sides in cwr(fans, 1 if r == 2 else 2):
            size = r-1+sum(l+2*t for l, t in sides)
            if size < limit:
                opts.append((size, (r, sides)))
    opts.sort()
    def bags(start, size, bag):
        if size >= 5:
            yield bag
        for i in range(start, len(opts)):
            delta, b = opts[i]
            if size+delta > limit:
                break
            yield from bags(i, size+delta, bag+(b,))
    hist, wins = Counter(), Counter()
    edges_checked = 0
    vertex_only = None
    for bag in bags(0, 1, ()):
        n, e = graph(bag)
        ecc = list(map(max, distances(n, e)))
        assert valid(bag) == (min(ecc) == 2 and max(ecc) == 4)
        if not valid(bag):
            continue
        k = exact(n, e)
        assert k == 3 + min(ordinary(3, bag).values()), bag
        after = [exact(n, e[:i]+e[i+1:]) for i in range(len(e))]
        edges_checked += len(e)
        verdict = max(after) < k
        assert verdict == test(bag), (bag, k, after)
        hist[n] += 1
        if verdict:
            wins[n] += 1
        elif vertex_only is None and all(
            exact(n, [(a, b) for a, b in e if u not in (a, b)]) < k for u in range(n)):
            vertex_only = (bag, k, e[after.index(k)])
    print('orders, total, critical', [(n, hist[n], wins[n]) for n in sorted(hist)])
    assert [(hist[n], wins[n]) for n in range(5, 10)] == [
        (1, 0), (6, 0), (28, 1), (83, 1), (225, 7)]
    assert sum(hist.values()) == 343 and sum(wins.values()) == 9
    assert edges_checked == 3121 and vertex_only is not None
    print('edge checks', edges_checked, 'vertex-only example', vertex_only)



def controls():
    def arm(t):
        return (2, ((0, t),))
    # Test exactly the stated vertex-only trap, not just any such witness.
    trap = ((3, (Z, (0, 1))),)*2
    n, e = graph(trap)
    assert n == 9 and e[0] == (0, 1)
    assert exact(n, e) == exact(n, e[1:]) == 5 and not test(trap)
    assert [exact(n, [(a, b) for a, b in e if v not in (a, b)])
            for v in range(n)] == [3] + [4]*8
    # One deep branch is not enough unless its hubs supply a diametral pair.
    assert not test(((5, (Z, (0, 1))),))
    assert valid(((4, ((1, 0), (1, 0))),))
    rich = tuple(arm(8+i%3) for i in range(12))
    assert cap(rich) == (arm(7),)*10
    assert test(rich)
    assert 3+min(ordinary(3, rich).values()) == 3+sum(7+i%3 for i in range(12))
    assert test((arm(1),)*2) and not test((arm(1),)*12)
    assert cap(((2, ((2, 1),)), arm(1))) is None
    assert cap((BARE, PLAIN, PLAIN, arm(1), arm(1))) is None
    # Raw F_3, without truncation, at both inflation thresholds.
    # Keep one branch marked and compare the 9 -> 10 ordinary copies
    # as well as 7 -> 8 triangles on the marked branch itself.
    for mark in [NONE, ('base', 0), ('spoke', 0)]:
        values = {}
        for count, t in product((9, 10), (7, 8)):
            rest = ordinary(3, (arm(7),)*count)
            values[count, t] = min(join(rest, branch(3, arm(t), mark)).values())
        for t in (7, 8):
            assert values[10, t] - values[9, t] == 6
        for count in (9, 10):
            assert values[count, 8] - values[count, 7] == 1
    # Forcing every color above 3 to be unique gives the wrong deletion value.
    b = (arm(1), (3, (Z, (0, 2))))
    n, e = graph(b)
    assert n == 10 and e[6] == (5, 0) and exact(n, e) == 5
    g = e[:6]+e[7:]
    assert exact(n, g) == 4 and exact(n, g, True) == 5
    for j, expected in [(3, 2), (4, 0)]:
        assert min(join(ordinary(j, b[:1]), branch(j, b[1], ('open', 2))).values()) == expected
    # Longest damaged distance: open a pentagon at its decorated root edge.
    x = ((5, ((1, 0), Z)), arm(1))
    n, e = graph(x)
    assert e[0] == (0, 1) and max(map(max, distances(n, e[1:]))) == 7
    print('PASS: independent fan/branch inflations, exceptions and diameter-seven damage')


if __name__ == '__main__':
    census(9)
    controls()
