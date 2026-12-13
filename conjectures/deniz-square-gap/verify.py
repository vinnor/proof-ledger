"""Exact checks."""
from itertools import combinations, product


def require(test):
    if not test:
        raise AssertionError("failed check")


def graph(n, edges):
    g = [set() for _ in range(n)]
    for a, b in edges:
        require(0 <= a < b < n and a not in g[b])
        g[a].add(b)
        g[b].add(a)
    return g


def components(g, vertices):
    left = set(vertices)
    parts = set()
    while left:
        comp = {left.pop()}
        todo = list(comp)
        while todo:
            new = left & g[todo.pop()]
            todo.extend(new)
            comp.update(new)
            left -= new
        parts.add(frozenset(comp))
    return parts


def square(g):
    result = []
    for i, nbrs in enumerate(g):
        ball = nbrs.copy()
        for j in nbrs:
            ball.update(g[j])
        result.append(ball - {i})
    return result


def maximal(g):
    # Scan all subsets; domination tests inclusion-maximality independently.
    v = set(range(len(g)))
    result = set()
    for k in range(len(g) + 1):
        for s in combinations(range(len(g)), k):
            if any(a in g[b] for a, b in combinations(s, 2)):
                continue
            if all(any(b in g[a] for a in s) for b in v.difference(s)):
                result.add(frozenset(s))
    return result


def family(t):
    return set(combinations(range(t), 2)) | {(i, i+t) for i in range(2*t)}


def check(t):
    n = 3*t
    g = graph(n, family(t))
    h = square(g)
    v = set(range(n))
    require(len(components(g, v)) == len(components(h, v)) == 1)
    require(max(map(len, maximal(g))) == t+1)
    im = maximal(h)
    expected = {frozenset(choice) for choice in
                product(*[(i+t, i+2*t) for i in range(t)])}
    leaves = set(range(2*t, 3*t))
    expected.update(frozenset({i} | (leaves - {i+2*t})) for i in range(t))
    require(im == expected and len(im) == 2**t+t)
    require(set(map(len, im)) == {t})
    require(all((h[i+2*t] == {i, i+t}) for i in range(t)))
    if t >= 2:
        nonsimp = {i for i in v if any(a not in g[b]
                                       for a, b in combinations(g[i], 2))}
        require(nonsimp == set(range(2*t)))
        for i in nonsimp:
            rem = v - {i} - h[i]
            wanted = {frozenset({j+2*t} if i < t else {j+t, j+2*t})
                      for j in range(t) if j != i % t}
            require(components(g, rem) == components(h, rem) == wanted)
    print(f"t={t}: alpha={t+1}, square maximal size={t}, count={len(im)}")
    if t == 3:
        print(sorted(tuple(sorted(s)) for s in im))


def main():
    # t=1 is P3 (complete square), t=2 is P6 (positive boundary).
    require(family(3) == {(0, 1), (0, 2), (1, 2), (0, 3), (1, 4),
                          (2, 5), (3, 6), (4, 7), (5, 8)})
    for t in range(1, 6):
        check(t)
    # Delete one leaf: the unit gap persists, but the square fails well-coveredness.
    damaged = graph(8, family(3) - {(5, 8)})
    require(max(map(len, maximal(damaged))) == 4)
    require(set(map(len, maximal(square(damaged)))) == {2, 3})
    # Delete a core edge instead: well-covered square persists, unit gap fails.
    path_core = graph(9, family(3) - {(0, 1)})
    require(max(map(len, maximal(path_core))) == 5)
    require(set(map(len, maximal(square(path_core)))) == {3})
    print("PASS: exact subsets, local remainders, and both negative controls")


if __name__ == "__main__":
    main()
