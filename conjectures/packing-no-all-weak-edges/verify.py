"""Exact certificate for one circulant and its single-edge subdivisions.

Run python3 -I -B verify.py. No input files, optimizer or external libraries.
"""
from collections import Counter, deque
from itertools import combinations

P = 37
U = {1, 10, 11, 26, 27, 36}
G = [{(x+a) % P for a in U} for x in range(P)]
A = ((0, 2, 4, 6, 9, 18, 21, 23, 25), (1, 5, 19, 24))
B = ((0, 1, 3, 6, 9, 15, 18, 22, 24, 31), (8, 13, 16, 21, 37), (2, 36))


def require(test, message):
    if not test:
        raise ValueError(message)


def subdivide(g, a, b):
    h = [row.copy() for row in g] + [{a, b}]
    h[a].remove(b)
    h[b].remove(a)
    h[a].add(len(g))
    h[b].add(len(g))
    return h


def distances(g):
    matrix = []
    for s in range(len(g)):
        d = [-1] * len(g)
        d[s] = 0
        q = deque([s])
        while q:
            x = q.popleft()
            for y in g[x]:
                if d[y] == -1:
                    d[y] = d[x] + 1
                    q.append(y)
        require(-1 not in d, "disconnected graph")
        matrix.append(d)
    return matrix


def histogram(d, i):
    # One node per feasible increasing sequence (including the empty one).
    n = len(d)
    after = [sum(1 << y for y in range(x+1, n) if d[x][y] > i)
             for x in range(n)]
    counts = Counter()

    def visit(candidates, size):
        counts[size] += 1
        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            visit(candidates & after[bit.bit_length()-1], size+1)

    visit((1 << n)-1, 0)
    return counts


def valid(d, colors):
    return (len(colors) == len(d) and min(colors) >= 1
            and all(colors[x] != colors[y] or d[x][y] > colors[x]
                    for x, y in combinations(range(len(d)), 2)))


def certify(d, classes, expected, target):
    n = len(d)
    diameter = max(map(max, d))
    require(diameter == len(classes)+1, "incorrect diameter")
    colors = [0] * n
    capacity = 0
    for i, (cls, triple) in enumerate(zip(classes, expected, strict=True), 1):
        h = histogram(d, i)
        b = max(h)
        require((b, h[b], sum(h.values())) == triple, "histogram mismatch")
        require(len(cls) == b, "capacity not attained")
        for x in cls:
            require(0 <= x < n and colors[x] == 0, "invalid or reused vertex")
            colors[x] = i
        capacity += b
        print(f"n={n}, label={i}: maximum={b}, maximizers={h[b]}, total={sum(h.values())}")
    require(n > capacity, "palette may stop below diameter")
    require(diameter - 1 + n - capacity == target, "lower bound mismatch")
    single = diameter
    for x, c in enumerate(colors):
        if c == 0:
            colors[x] = single
            single += 1
    require(valid(d, colors) and max(colors) == target, "invalid full coloring")
    return colors


def main():
    require(all(len(G[x]) == 6 and x not in G[x] and
                all(x in G[y] for y in G[x]) for x in range(P)), "not simple 6-regular")
    edges = [(x, y) for x in range(P) for y in sorted(G[x]) if x < y]
    require(len(edges) == 111, "incorrect edge count")
    h = subdivide(G, 0, 1)
    d, dh = distances(G), distances(h)
    certify(d, A, ((9, 2553, 224110), (4, 296, 1444)), 26)
    colors = certify(dh, B, ((10, 1393, 390838), (5, 22, 1882), (2, 16, 55)), 24)
    for a, b in edges:
        # Exhibit an isomorphism, including the new vertex, onto each S_e(G).
        p = [(a + (b-a)*x) % P for x in range(P)] + [P]
        target = subdivide(G, a, b)
        require(set(p) == set(range(P+1)) and (p[0], p[1]) == (a, b)
                and all({p[y] for y in h[x]} == target[p[x]]
                        for x in range(P+1)), "not a subdivision isomorphism")
    require((d[0][1], dh[0][1]) == (1, 2), "endpoint control failed")
    require((d[2][36], dh[2][36]) == (3, 4), "label-3 control failed")
    wrong = [row.copy() for row in h]
    wrong[0].add(1)
    wrong[1].add(0)
    require(not valid(distances(wrong), colors), "retained-edge control failed")
    print("G: 26 colors. Every single-edge subdivision: 24 colors. All 111 edges weak.")


if __name__ == "__main__":
    main()
