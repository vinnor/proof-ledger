"""Exact, bounded checks accompanying the graph-theoretic proof (Python 3.10+)."""
from itertools import combinations, product

LABELS = (2, 3, 4, 5, 6)


def check(value, expected, what):
    if value != expected:
        raise ValueError(f"{what}: obtained {value!r}, expected {expected!r}")


def distances(n, edges):
    # Floyd--Warshall with integral distances; n is larger than a finite distance.
    d = [[0 if i == j else n for j in range(n)] for i in range(n)]
    for i, j in edges:
        d[i][j] = d[j][i] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def local_counts(family, demand):
    # Each leaf ordering is represented once by fixing increasing leaf labels.
    # Vertex 0 is x, 1..4 are its leaves. All tested graphs are connected.
    leaves = range(1, 5)
    star = [(0, j) for j in leaves]
    counts = [0, 0]
    if family == "parents":
        parents = tuple(combinations(leaves, demand))
        graphs = ([(p, 5) for p in a] + [(p, 6) for p in b]
                  for a, b in product(parents, repeat=2))
        n = 7
    else:
        n = 6 + demand
        graphs = ([(p, 5)] + [(5, j) for j in range(6, n)] for p in leaves)
    for extra in graphs:
        d = distances(n, star + extra)
        # Star labels are distinct, so only pairs involving a new vertex matter.
        for center in LABELS:
            fixed = (center,) + tuple(i for i in LABELS if i != center)
            for other in product(LABELS, repeat=n-5):
                a = fixed + other
                gaps = [d[i][j]-a[j] for j in range(5, n)
                        for i in range(j) if a[i] == a[j]]
                counts[0] += all(g > 0 for g in gaps)
                counts[1] += all(g >= 0 for g in gaps)
    return tuple(counts)


def edge_mask(pairs, edges):
    return sum(1 << pairs.index(tuple(sorted(e))) for e in edges)


def color_conflicts(n, pairs, k):
    # A coloring is proper iff its monochromatic-pair mask misses the edge mask.
    # Color permutations give duplicate masks; discard them without changing existence.
    return {sum(1 << bit for bit, (i, j) in enumerate(pairs) if a[i] == a[j])
            for a in product(range(k), repeat=n)}


def ordinary_checks():
    pairs = list(combinations(range(6), 2))
    cliques = [edge_mask(pairs, combinations(s, 2)) for s in combinations(range(6), 4)]
    stars = [sum(1 << j for j, pair in enumerate(pairs) if v in pair) for v in range(6)]
    three = color_conflicts(6, pairs, 3)
    four = color_conflicts(6, pairs, 4)

    def has_k4(g):
        return any(g & c == c for c in cliques)

    def subquartic(g):
        return all((g & star).bit_count() <= 4 for star in stars)

    def admits(g, masks):
        return any(g & m == 0 for m in masks)

    k4 = cliques[0]  # padded by two isolated vertices
    wheel = edge_mask(pairs, [(0, v) for v in range(1, 6)]
                      + [(v, 1 + v % 5) for v in range(1, 6)])
    for g, profile in [(k4, (True, True, False, True)),
                       (wheel, (False, False, False, True)),
                       (0, (False, True, True, True))]:
        check((has_k4(g), subquartic(g), admits(g, three), admits(g, four)),
              profile, "ordinary coloring control")
    total = 1 << len(pairs)
    qualifying = 0
    for g in range(total):
        if subquartic(g) and not has_k4(g):
            check(admits(g, three), True, f"three-colorability of edge mask {g}")
            qualifying += 1
    check((total, qualifying), (32768, 25313), "enumeration totals")
    return total, qualifying


def main():
    p, q = local_counts("parents", 2), local_counts("outside", 2)
    check((p, q), ((0, 162), (0, 36)), "strict and non-strict packing controls")
    one = (local_counts("parents", 1)[0], local_counts("outside", 1)[0])
    check(one, (24, 6), "relaxed incidence controls")
    total, good = ordinary_checks()
    print(f"Packing witnesses: strict {p[0]}/{q[0]}; non-strict {p[1]}/{q[1]}; reduced incidence {one[0]}/{one[1]}.")
    print(f"Six-vertex graphs: {good}/{total} K4-free and subquartic; all {good} three-colorable.")
    print("[OK] packing-triple-356: exact bounded checks and controls passed.")


if __name__ == "__main__":
    main()
