"""Finite checks for the written fixed-step theorem. Python 3.12+, stdlib."""
from itertools import combinations


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    neighbors = [0] * n
    for a, b in edges:
        check(a != b and not (neighbors[a] >> b & 1), ("bad edge", a, b))
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    return neighbors


def square(g):
    # A pair of opposite vertices with two common neighbors, chords allowed.
    return any((a & b).bit_count() >= 2 for a, b in combinations(g, 2))


def sparse(g, s):
    return all((g[v] & s).bit_count() <= 1 for v in vertices(s))


def sparse_max(g):
    """Branch on vertices in order. A nonsparse set has no sparse extension."""
    best = 0

    def extend(chosen, available):
        nonlocal best
        best = max(best, chosen.bit_count())
        while (chosen | available).bit_count() > best:
            bit = available & -available
            available ^= bit
            if sparse(g, chosen | bit):
                extend(chosen | bit, available)

    extend(0, (1 << len(g)) - 1)
    return best


def perfect(g):
    """Test every induced subgraph directly, without the Berge criterion."""
    omega = [0]
    chi = [0]
    for s in range(1, 1 << len(g)):
        bit = s & -s
        rest = s ^ bit
        neighbors = g[bit.bit_length() - 1]
        omega.append(max(omega[rest], 1 + omega[rest & neighbors]))
        # One color class contains the pivot. The rest of that class
        # is an independent subset of the pivot's non-neighbors.
        pool = rest & ~neighbors
        t = pool
        colors = 1 + chi[rest]
        while t:
            if omega[t] == 1:
                colors = min(colors, 1 + chi[rest ^ t])
            t = (t - 1) & pool
        if colors != omega[s]:
            return False
        chi.append(colors)
    return True


def small_graphs():
    counts = []
    minima = []
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        accepted = 0
        least = n + 1
        for mask in range(1 << len(pairs)):
            g = graph(n, (pairs[k] for k in vertices(mask)))
            if n == 4:
                dense = min(a.bit_count() for a in g) >= 2
                check(square(g) == dense, ("four-set", mask))
            if square(g) or not perfect(g):
                continue
            accepted += 1
            d = max(s.bit_count() for s in range(1 << n) if sparse(g, s))
            check(d == sparse_max(g), ("branch and bound", n, mask))
            least = min(least, d)
            if n >= 2:
                check(3 * d - n >= (3 if n <= 3 else 4), ("surplus", n, mask))
        counts.append(accepted)
        minima.append(least)
    check(minima == [0, 1, 2, 2, 3, 3, 4], ("minimum d", minima))
    print("Admissible labeled graphs n=0..6:", counts, "minimum d:", minima)


def incidence_example():
    # Lines 7..13, points 0..6. Construct the line graph from scratch.
    edges = [(a + 7, (a + b) % 7) for a in range(7) for b in (0, 1, 3)]
    root = graph(14, edges)
    check(all(v.bit_count() == 3 for v in root) and not square(root), "root")
    check(all(a >= 7 > b for a, b in edges), "bipartition")
    line = graph(len(edges), ((i, j) for i, j in combinations(range(len(edges)), 2)
                              if set(edges[i]).intersection(edges[j])))
    check(len(line) == 21 and not square(line), "line graph")
    check(sparse_max(line) == 9, "incidence example")
    print("Incidence example: 14 root vertices, 21 edges, line graph d=9")


def circular(s):
    return "111" not in s + s[:2]


def arithmetic():
    for h in range(6, 202, 2):
        word = "110" * (h // 3) + ("", "0", "10")[h % 3]
        d = word.count("1")
        check(len(word) == h and circular(word), ("selection", h))
        check(d == 2 * h // 3 and 5 * d >= 3 * h, ("cycle ratio", h))
        if h <= 16:
            cycle = graph(h, ((i, (i + 1) % h) for i in range(h)))
            check(sparse_max(cycle) == d, ("circular optimum", h))
    for h in range(1, 201):
        word = ("110" * h)[:h - 1]
        check("111" not in word and 3 * word.count("1") >= 2 * h - 6, ("path", h))
    for s in range(5, 201):
        for r in range(s + 1):
            check(max(3 * r - s, 2 * s - 4 * r - 1) > 0, ("leaf gain", s, r))
            # Test the tight order n=2s+1; larger orders only help.
            cost = s if 3 * r >= s else s + 1 + r
            check(2 * s + 1 - cost >= 4, ("leaf remainder", s, r))
    check(4 * 4 - 3 * 3 > 2 * 3, "interval gain")
    check(4 * 7 > 3 * 9 and 3 * 2 > 5, "density comparisons")


def negative_controls():
    k4 = graph(4, combinations(range(4), 2))
    check(perfect(k4) and square(k4), "non-induced four-cycle")
    c5 = graph(5, ((i, (i + 1) % 5) for i in range(5)))
    check(not square(c5) and not perfect(c5), "imperfection")
    check(not sparse(c5, 0b111), "three-vertex path")
    check(not circular("110101"), "wraparound")
    c10 = graph(10, ((i, (i + 1) % 10) for i in range(10)))
    check(8 * sparse_max(c10) < 5 * 10, "5/8 fails on a ten-cycle")
    check(3 * sparse_max(graph(3, combinations(range(3), 2))) - 3 < 4,
          "order-three surplus exception")


if __name__ == "__main__":
    small_graphs()
    incidence_example()
    arithmetic()
    negative_controls()
    print("PASS: demirci-defective-ramsey-31 finite controls (not a formal proof)")
