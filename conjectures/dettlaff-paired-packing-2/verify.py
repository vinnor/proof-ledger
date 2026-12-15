"""Finite controls for the interval characterization. Python 3.10+, standard library."""
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without optimization so every assertion is active.")


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def parameters(n, edges):
    """Directly minimize over paired dominating sets and maximize over packings."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    if 0 in adj:
        return None
    full = (1 << n) - 1
    # Unions of open neighborhoods for all vertex subsets.
    neighbors = [0] * (full + 1)
    matchable = [False] * (full + 1)
    matchable[0] = True
    gamma = n + 1
    for a in range(1, full + 1):
        u = (a & -a).bit_length() - 1
        rest = a ^ (1 << u)
        neighbors[a] = neighbors[rest] | adj[u]
        if a.bit_count() % 2 == 0:
            matchable[a] = any(matchable[rest ^ (1 << v)] for v in bits(rest & adj[u]))
            if matchable[a] and (neighbors[a] | a) == full:
                gamma = min(gamma, a.bit_count())
    if n == 0:
        gamma = 0
    balls = []
    for u in range(n):
        reached = 1 << u
        for _ in range(3):
            reached |= neighbors[reached]
        balls.append(reached)
    rho = max(a.bit_count() for a in range(full + 1)
              if all((balls[v] & a) == 1 << v for v in bits(a)))
    assert 2 * rho <= gamma <= n
    return gamma, rho


def templates(n, k, edge):
    """Generate masks from the recipes alone; no domination or distance tests."""
    vertices = set(range(n))

    def clique(group):
        return sum(edge[u, v] for u, v in combinations(group, 2))

    def match(group):
        if not group:
            yield 0
            return
        u, *rest = group
        for v in rest:
            for tail in match([w for w in rest if w != v]):
                yield edge[u, v] | tail

    floors, roofs, dense = set(), set(), set()
    for ends in combinations(range(n), 2 * k):
        leaves = sorted(vertices.difference(ends))
        for base in match(ends):
            for targets in product(ends, repeat=len(leaves)):
                floors.add(base | sum(edge[u, v] for u, v in zip(leaves, targets)))

    if k == 1:
        roofs.add(clique(vertices))
        return floors, roofs, roofs.copy()
    # The roots are ordered by label. Each other vertex gets a bag or the core.
    for roots in combinations(range(n), k):
        others = sorted(vertices.difference(roots))
        for word in product(range(k + 1), repeat=len(others)):
            parts = [[] for _ in range(k + 1)]
            for v, label in zip(others, word):
                parts[label].append(v)
            core = parts.pop()
            if not all(parts):
                continue
            mask = clique(core)
            for root, group in zip(roots, parts):
                mask |= clique(group + [root])
                mask |= sum(edge[u, v] for u in core for v in group)
            roofs.add(mask)
            if sum(len(g) > 1 for g in parts) <= (1 if k == 2 else 0):
                dense.add(mask)
    return floors, roofs, dense


def closure(generators, full, upward):
    """Enumerate all choices of optional edges in a principal up- or down-set."""
    masks = set()
    for seed in generators:
        optional = (full ^ seed) if upward else seed
        chosen = optional
        while True:
            masks.add(seed ^ chosen)
            if not chosen:
                break
            chosen = (chosen - 1) & optional
    return masks


def extrema(layer, m, upward):
    # Dynamic programming over ALL masks. Propagate the existence of any
    # smaller member, not only a smaller member at distance one. Complement
    # reverses inclusion, so the same computation also gives maxima.
    flip = 0 if upward else (1 << m) - 1
    seen = bytearray(1 << m)
    extremal = set()
    for a in range(1 << m):
        if any(seen[a ^ (1 << i)] for i in bits(a)):
            seen[a] = 1
        elif (a ^ flip) in layer:
            seen[a] = 1
            extremal.add(a ^ flip)
    return extremal


def exhaustive(n):
    edges = list(combinations(range(n), 2))
    m = len(edges)
    full = (1 << m) - 1
    edge = {}
    for i, (u, v) in enumerate(edges):
        edge[u, v] = edge[v, u] = 1 << i
    layers = {k: set() for k in range(1, n // 2 + 1)}
    if n == 0:
        layers[0] = set()
    eligible = 0
    for mask in range(full + 1):
        pair = parameters(n, (edges[i] for i in bits(mask)))
        if pair is None:
            continue
        eligible += 1
        gamma, rho = pair
        if gamma == 2 * rho:
            layers[rho].add(mask)
    if n == 0:
        assert layers == {0: {0}}
    if n == 1:
        assert eligible == 0
    summary = {}
    for k, layer in layers.items():
        if not k:
            continue
        floors, roofs, dense = templates(n, k, edge)
        assert layer == closure(floors, full, True) & closure(roofs, full, False)
        assert floors == extrema(layer, m, True)
        assert roofs == extrema(layer, m, False)
        top = m if k == 1 else comb(n, 2) - k * (n - 2)
        assert {g.bit_count() for g in layer} == set(range(n - k, top + 1))
        assert {g for g in layer if g.bit_count() == top} == dense
        assert {g for g in layer if g.bit_count() == n - k} == floors
        summary[k] = (len(layer), len(floors), len(roofs), len(dense))
    print(f"n={n}: {eligible}/{full + 1} isolate-free; k: {summary}")
    return full + 1, eligible, sum(map(len, layers.values()))


def examples():
    assert parameters(3, [(0, 1)]) is None
    assert parameters(5, [(i, (i + 1) % 5) for i in range(5)]) == (4, 1)
    triangle = [(0, 1), (1, 2), (0, 2)]
    assert parameters(6, triangle + [(i, i + 3) for i in range(3)]) == (4, 1)
    assert parameters(6, triangle + [(u + 3, v + 3) for u, v in triangle]) == (4, 2)
    path = [(i, i + 1) for i in range(4)]
    assert parameters(5, path) == (4, 2)
    assert parameters(5, path + [(0, 2)]) == (2, 1)
    cross = [(0, 1), (1, 2), (2, 3), (4, 5)]
    assert parameters(6, cross) == parameters(6, cross + [(3, 4), (2, 4)]) == (4, 2)
    # k=3 on eight vertices: a dense roof, and a maximal but less dense one.
    pairs = [(0, 1), (2, 3), (4, 5)]
    dense = pairs + [(6, 7)] + list(product([1, 3, 5], [6, 7]))
    sparse = pairs + [(0, 6), (1, 6)] + list(product([1, 3, 5, 6], [7]))
    assert (len(dense), len(sparse)) == (10, 9)
    for roof in (dense, sparse):
        assert parameters(8, roof) == (6, 3)
        for edge in set(combinations(range(8), 2)).difference(roof):
            assert parameters(8, roof + [edge])[1] < 3


if __name__ == "__main__":
    examples()
    print("Counts per positive k: layer, minimal, maximal, most edges")
    totals = tuple(map(sum, zip(*(exhaustive(n) for n in range(7)))))
    assert totals[0] == 33868
    print("PASS: graphs, isolate-free, equality (including order zero):", totals)
