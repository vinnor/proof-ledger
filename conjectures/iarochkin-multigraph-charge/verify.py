"""Exact, finite controls for the loopless multigraph charge theorem.
The mathematical proof is in paper.tex and does not use the enumeration.
Run with Python 3.12+, standard library only.
"""
from itertools import combinations, product
from collections import Counter


def check(condition):
    if not condition:
        raise AssertionError("Exact check failed")


def multigraphs(n):
    """All labelled loopless multigraphs of max degree <= 5."""
    pairs = list(combinations(range(n), 2))
    room = [5] * n
    edges = []

    def visit(i):
        if i == len(pairs):
            yield tuple(edges)
            return
        a, b = pairs[i]
        yield from visit(i + 1)
        for m in range(1, 1 + min(room[a], room[b])):
            edges.append((a, b, m))
            room[a] -= m
            room[b] -= m
            yield from visit(i + 1)
            room[a] += m
            room[b] += m
            edges.pop()
    yield from visit(0)


def bits_equal(mask, i, j):
    return ((mask >> i) & 1) == ((mask >> j) & 1)


def charges(n, edges, controls=False):
    pops = range(1 << n)
    inc = [[] for _ in range(n)]
    for a, b, m in edges:
        check(0 <= a < b < n and m > 0)
        inc[a].extend([b] * m)
        inc[b].extend([a] * m)
    if controls:
        check(all(len(row) <= 5 for row in inc))
    counts = set()
    table = []
    for s in pops:
        bits = [(s >> v) & 1 for v in range(n)]
        bad = []
        # Direct test via the opposite-side condition, with repetitions.
        for v, row in enumerate(inc):
            if sum(bits[w] != bits[v] for w in row) < len(row) // 2:
                bad.append(v)
        p = sum(bits)
        if not bad:
            counts.add(2 * p - n)
        if controls:
            energy = sum(m for a, b, m in edges if bits[a] == bits[b])
            bplus = sum(bits[v] for v in bad)
            table.append((energy, p - bplus, p + len(bad) - bplus, bad))
    if controls:
        check(counts and counts == {-q for q in counts})
        check(sorted(counts) == list(range(min(counts), max(counts) + 1, 2)))
        for s, (e, lo, hi, bad) in enumerate(table):
            for v in bad:
                f, low, high, _ = table[s ^ (1 << v)]
                check(f <= e - 2 and low >= lo and high <= hi)
            for a, b in combinations(bad, 2):
                if table[s ^ (1 << a) ^ (1 << b)][0] >= e:
                    check(bits_equal(s, a, b))
                    check(inc[a].count(b) >= 2)
                    for v, w in ((a, b), (b, a)):
                        outside = sum(t != w and bits_equal(s, v, t)
                                      for t in inc[v])
                        check(outside <= 1)
    return counts


def local_checks():
    # d<=5, integer like counts, a heavy bundle of multiplicity r.
    exceptions = 0
    for d, f in product(range(2, 6), repeat=2):
        for r in range(1, min(d, f) + 1):
            for x, y in product(range(r, d + 1), range(r, f + 1)):
                if x <= (d + 1) // 2 or y <= (f + 1) // 2:
                    continue
                if d - 2*x + f - 2*y + 2*r >= 0:
                    exceptions += 1
                    check(r >= 2 and x - r <= 1 and y - r <= 1)
    check(exceptions)
    # The level argument really needs the noncommutation case:
    # two vertices joined by three edges and signed alike.
    check(charges(2, [(0, 1, 3)], True) == {0})
    check(charges(3, [(0, 1, 2), (0, 2, 2)], True) == {-1, 1})
    check(charges(5, [(0, 1, 5), (2, 3, 4)], True) == {-1, 1})
    check(charges(5, [], True) == set(range(-5, 6, 2)))
    # Iarochkin et al., Proposition 7.4: K_{2,6} is simple but exceeds the degree cap.
    check(charges(8, [(a, b, 1) for a in range(2) for b in range(2, 8)]) == {-4, 0, 4})
    # Outside the hypothesis even a star with
    # three leaves (each spoke doubled) misses balanced charge.
    check(charges(4, [(0, b, 2) for b in range(1, 4)]) == {-2, 2})
    print("Local cases and positive/negative controls passed.")


if __name__ == "__main__":
    local_checks()
    census = Counter()
    for n in range(6):
        for g in multigraphs(n):
            charges(n, g, True)
            census[n] += 1
        print("vertices", n, "labelled graphs", census[n])
    check(tuple(census[n] for n in range(6)) == (1, 1, 6, 69, 1620, 62781))
    check(sum(census[n] << n for n in census) == 2035491)
    print("total graphs", sum(census.values()),
          "total signed inputs", sum(census[n] << n for n in census))
