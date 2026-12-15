"""Finite controls for the rooted criterion, not a proof of its universal claims."""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run these checks without Python optimization.")


def bits(x):
    while x:
        a = x & -x
        yield a
        x ^= a


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x


def union(it):
    s = 0
    for a in it:
        s |= a
    return s


@cache
def partitions(mask):
    if not mask:
        return ((),)
    b = mask & -mask
    return tuple((b | extra,) + tail
                 for extra in subsets(mask ^ b)
                 for tail in partitions(mask ^ b ^ extra))


def make(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        adj[1 << i] |= 1 << j
        adj[1 << j] |= 1 << i
    return adj


def direct(adj):
    """Definition-only comparison, including exact perfect matching on induced sets."""
    V = sum(adj)

    @cache
    def perfect(S):
        if not S:
            return True
        x = S & -S
        return any(perfect(S ^ x ^ y) for y in bits(S & adj[x]))

    dom = [X for X in subsets(V)
           if all(adj[v] & X for v in bits(V ^ X))]
    return (min(X.bit_count() for X in dom),
            min(X.bit_count() for X in dom if perfect(X)))


def rooted(adj):
    V = sum(adj)
    for D in subsets(V):
        if all(bool(adj[v] & D) == (not bool(v & D)) for v in adj):
            yield D


def probe_sets(adj):
    nbh = {v: adj[v] | v for v in adj}
    groups = {}
    for v, x in nbh.items():
        if not any(y != x and y & x == y for y in nbh.values()):
            groups.setdefault(x, []).append(v)
    for reps in product(*groups.values()):
        yield sum(reps)


def has_tree(owners, red, A):
    """Actually choose two different probes per block and build a tree by union."""
    parts = tuple(bits(A))

    def go(i, comp):
        if i == len(red):
            return len(comp) == 1
        for x, y in combinations(bits(red[i]), 2):
            for a in bits(owners[x]):
                for b in bits(owners[y]):
                    I = next(c for c in comp if a & c)
                    J = next(c for c in comp if b & c)
                    if I != J and go(i + 1, tuple(c for c in comp if c not in (I, J)) + (I | J,)):
                        return True
        return False
    return go(0, parts)


def obstruction(adj, D, probes, stats, only_A=None):
    """Test both versions. Returns least size, or 0 if no obstruction."""
    V = sum(adj)
    W = V ^ D
    closed = {v: v | adj[v] for v in adj}
    L = {v: closed[v] & D for v in bits(probes)}

    @cache
    def common(S):
        out = V
        for v in bits(S):
            out &= closed[v]
        return out

    @cache
    def shadow(P):
        return sum(d for d in bits(D) if adj[d] & common(P & ~closed[d]))

    @cache
    def split(P):
        for X in subsets(P):
            if any(adj[x] & W & common(P ^ X) for x in bits(W & common(X))):
                return True
        return False

    least = [len(adj) + 1] * 2
    for A in sorted(subsets(D), key=int.bit_count):
        if not A or (only_A is not None and A != only_A):
            continue
        I = sum(v for v in L if not L[v] & ~A)
        k = A.bit_count() - 1
        for blocks in partitions(I):
            if len(blocks) < k:
                continue
            for red in combinations(blocks, k):
                if not all(split(R) for R in red):
                    continue
                if not has_tree(L, red, A):
                    continue
                blue = [P for P in blocks if P not in red]
                fams = [(union(shadow(blue[b.bit_length()-1]) for b in bits(m)), m.bit_count())
                        for m in subsets((1 << len(blue)) - 1)]
                if not all((Q & ~A).bit_count() >= t for Q, t in fams):
                    stats["Hall rejection"] += 1
                    continue
                shadow_red = union(shadow(R) for R in red)
                if not any(not Q & A and Q.bit_count() == t and not shadow_red & ~Q for Q, t in fams):
                    stats["barrier rejection"] += 1
                    continue
                least[0] = min(least[0], k+1)
                if shadow_red:
                    stats["forced nonempty barrier"] += 1
                vs = list(bits(I))
                if all(has_tree(dict(zip(vs, tie)), red, A)
                       for tie in product(*(tuple(bits(L[v])) for v in vs))):
                    least[1] = min(least[1], k+1)

    assert least[0] == least[1], (adj, D, probes, least)
    return least[0] if least[0] <= len(adj) else 0


def graphs(n):
    """Orbit marking over all labeled graphs; no atlas or external data."""
    pairs = list(combinations(range(n), 2))
    idx = {p: 1 << i for i, p in enumerate(pairs)}
    perms = [[idx[tuple(sorted((p[i], p[j])))] for i, j in pairs]
             for p in permutations(range(n))]
    seen = set()
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        pos = [i for i in range(len(pairs)) if mask & (1 << i)]
        orbit = {sum(p[i] for i in pos) for p in perms}
        seen.update(orbit)
        adj = make(n, (pairs[i] for i in pos))
        if all(adj.values()):
            yield adj, len(orbit)
    assert len(seen) == 1 << len(pairs)


def decorated(n, edges):
    out = []
    for i, (d, e) in enumerate(edges):
        x, u, v, y = range(n + 4*i, n + 4*i + 4)
        out += [(d, x), (d, u), (u, x), (u, v), (v, e), (v, y), (y, e)]
    return make(n+4*len(edges), out)


def edge_number(adj):
    """Minimum edge-list length by breadth-first search on covered vertex sets."""
    V = sum(adj)
    covers = {x | adj[x] | y | adj[y] for x in adj for y in bits(adj[x])}
    seen = frontier = {0}
    k = 0
    while V not in seen:
        frontier = {s | c for c in covers for s in frontier} - seen
        assert frontier
        seen = seen | frontier
        k += 1
    return k


def shrinking():
    """Compare strict expansion to actual choice of a tree, including repeated sets."""
    for n in range(1, 6):
        V = (1 << n) - 1
        owners = {v: v for v in bits(V)}
        total = good = 0
        for family in combinations_with_replacement(range(1, V+1), n-1):
            total += 1
            expands = all(union(F).bit_count() > j
                          for j in range(1, n) for F in combinations(family, j))
            assert expands == has_tree(owners, family, V), (n, family)
            good += expands
        assert total == (1, 3, 28, 680, 46376)[n-1]
        assert good == (1, 1, 7, 188, 16626)[n-1]
        print("shrinking (order, families, positive):", n, total, good)


def main():
    shrinking()
    stats = Counter()
    for n in range(7):
        count = 0
        for adj, orbit in graphs(n):
            count += orbit
            stats["isomorphism types"] += 1
            g, p = direct(adj)
            assert p == 2 * edge_number(adj) <= 2 * g
            stats["labeled equality" if p == 2*g else "labeled strict"] += orbit
            found = False
            for D in rooted(adj):
                for probes in probe_sets(adj):
                    stats["root and probe choices"] += 1
                    a = obstruction(adj, D, probes, stats)
                    assert bool(a) == (p < 2*D.bit_count()), (adj, D, probes, g, p, a)
                    found |= not a
            assert found == (p == 2*g)
        assert count == (1, 0, 1, 4, 41, 768, 27449)[n], (n, count)
    for n, edges, expected in [
        (0, [], (0, 0)), (2, [(0, 1)], (1, 2)),
        (5, [(0, i) for i in range(1, 5)], (1, 2)),
        (4, [(0, 1), (2, 3)], (2, 4)),
        (6, [(0, 1), (2, 3), (3, 4), (4, 5), (5, 2)], (3, 4)),
        *[(t, [(i, (i+1) % t) for i in range(t)], value)
          for t, value in [(4, (2, 2)), (5, (2, 4)), (6, (2, 4))]]]:
        assert direct(make(n, edges)) == expected
    for n, edges, loss in [(2, [(0, 1)], 2), (3, [(0, 1), (1, 2)], 3),
                            (4, [(0, 1), (0, 2), (0, 3)], 4),
                            (3, [(0, 1), (1, 2), (2, 0)], 0)]:
        adj = decorated(n, edges)
        assert direct(adj) == (n, 2 * (n - bool(loss)))
        assert obstruction(adj, (1 << n)-1, next(probe_sets(adj)), stats) == loss
    # Existential vs universal rooting on the three-vertex path.
    path = make(3, [(0, 1), (1, 2)])
    assert direct(path) == (1, 2)
    probes = next(probe_sets(path))
    assert not obstruction(path, 2, probes, Counter())
    assert obstruction(path, 5, probes, Counter()) == 1
    cycle = make(5, [(i, (i+1) % 5) for i in range(5)])
    # Roots 0 and 2. An edge from 2 can cover either 0 or 4, but not both.
    covered = [4 | cycle[4] | w | cycle[w] for w in bits(cycle[4])]
    assert {C & 17 for C in covered} == {1, 16}
    assert not obstruction(cycle, 5, 31, Counter(), only_A=1)
    # a,b,c,d = 0..3; x,y,z,t = 4..7; u,w,p = 8..10; two leaves 11,12.
    barrier_graph = make(13, [(0, 4), (0, 6), (1, 5), (1, 7), (4, 8), (5, 8),
                              (6, 9), (7, 9), (2, 8), (2, 9), (8, 9), (0, 10),
                              (1, 10), (3, 10), (2, 11), (3, 12)])
    assert direct(barrier_graph) == (4, 6)
    assert obstruction(barrier_graph, 15, next(probe_sets(barrier_graph)), stats, only_A=3) == 2
    # Check both specific partitions independently of the common-set formulas.
    def sponsors(P):
        return sum(r for r in bits(15) if any(
            P & ~(r | barrier_graph[r] | w | barrier_graph[w]) == 0
            for w in bits(barrier_graph[r])))

    assert [sponsors(P) for P in (48, 3, 192, 240)] == [4, 11, 4, 0]
    assert stats == {
        "isomorphism types": 156, "root and probe choices": 1356,
        "labeled equality": 10619, "labeled strict": 17645,
        "Hall rejection": 12741, "barrier rejection": 1001,
        "forced nonempty barrier": 2,
    }, stats
    print(dict(stats))
    print("PASS")


if __name__ == "__main__":
    main()
