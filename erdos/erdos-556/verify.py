"""Supplemental exact checks, not a proof of the graph reductions or a Lean replay."""
from itertools import combinations, permutations, product
from math import comb


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def boundaries():
    """Check edge thresholds and the classical four-block construction."""
    for n, order, colour_edges in (
        (4, 13, 26), (5, 17, 46), (6, 21, 70), (7, 25, 100),
        (8, 29, 136), (9, 33, 176), (10, 37, 222), (11, 41, 274),
        (12, 45, 330), (14, 53, 460), (16, 61, 610), (18, 69, 782),
    ):
        require(4*n - 3 == order, ("order", n))
        require((comb(order, 2) + 2)//3 == colour_edges, ("average", n))
    for n, cap in ((8, 135), (9, 175), (10, 220), (12, 316),
                   (14, 459), (16, 592), (18, 779)):
        require(3*cap < comb(4*n - 3, 2), ("cap comparison", n))
    for n in range(5, 34, 2):
        blocks = [i//(n - 1) for i in range(4*n - 4)]
        require([blocks.count(i) for i in range(4)] == [n - 1]*4, ("blocks", n))
        for x, y in combinations(range(len(blocks)), 2):
            a, b = blocks[x], blocks[y]
            if a != b:
                bit = 1 if (a ^ b) >= 2 else 0
                require(((a >> bit) ^ (b >> bit)) & 1, ("cut", x, y))


def assignment():
    """Two outsiders with the same neighbours in K7: d+1 versus d+2."""
    def spanning(degree):
        def edge(u, v):
            return max(u, v) < 7 or min(u, v) < degree
        for seq in permutations(range(1, 9)):
            if all(edge(a, b) for a, b in zip((0,) + seq, seq + (0,))):
                return True
        return False

    require(not spanning(2) and spanning(3), "red insertion boundary")
    for k in range(4, 65):
        for deficit in range(k - 1):
            require(2*k - deficit - 1 >= k + 1, ("pre-clique", k, deficit))
            # Distinct contacts for u and x in the opposite pre-clique.
            for contact in range(2*k):
                options = set(range(1, 2*k)) - {contact}
                require(len(options) >= 2*k - 2, ("blue path", k, contact))
            for taken in range(1, deficit + 1):
                require(deficit + 2 - (taken - 1) >= 3, "last insertion")


def weighted_paths():
    """All labelled graphs on 4 vertices; all weights from {0,1,2,3}."""
    vertices = range(4)
    edges = tuple(combinations(vertices, 2))
    walks = [order for size in range(1, 5) for order in permutations(vertices, size)]
    for mask in range(1 << len(edges)):
        graph = {edge for i, edge in enumerate(edges) if mask & (1 << i)}
        degrees = [sum(x in edge for edge in graph) for x in vertices]
        paths = {tuple(sorted(p)) for p in walks
                 if all(tuple(sorted(pair)) in graph for pair in zip(p, p[1:]))}
        for w in product(range(4), repeat=4):
            cap = max(sum(w[x] for x in path) for path in paths)
            total = sum(w[x]*(degrees[x] + 1) for x in vertices)
            require(total <= 4*cap, ("weighted path", mask, w))


def beta(k, x):
    """Upper allowances for the alternative three-core comparison, not the ear tables."""
    if k == 5:
        return (64, 42, 35, 29, 23, 18, 14, 10, 7, 4, 1)[x]
    if not x:
        return (88, 121, 158, 201, 248, 301, 240, 260, 280, 300)[k-6]
    t = 2*k - x
    if k <= 9:
        def peel(u):
            return (u + 1)**2 // 4
        def price(a):
            u = 2*k + 1 + t - a
            return comb(2*k, 2) + peel(u) + a*(t-a) - peel(2*k) - (k-1)*u
        return max(0, max(price(a) for a in range(t+1)))
    if x < k:
        return 4*k + k*(k-1) if k <= 11 else 120 + 35*(k-12)
    return min((70, 70, 79, 90, 101, 113)[k-10], k+2+(k-2)*t)


def margin(k):
    scores = [x*(4*k+x) + 4*beta(k, x) for x in range(2*k+1)]
    rows = []
    for x in range(2*k+1):
        for y in range(x+1):
            for z in range(min(y, 4*k+10-x-y)+1):
                r = max(0, x+y+z-4*k-2)

                def cost(n):
                    return max((k+1)*(n-3*k-2), 0,
                               n-3 if r >= 7 else n-2*k-2 if r >= 5 else 0)

                if k <= 7:
                    loss = max(4*(cost(x+y)+cost(x+z)), 2 if r >= 4 else 0)
                elif k <= 11:
                    loss = 4*(k+1)*max(0, x+y-3*k-2)
                else:
                    loss = 0
                slack = 4*k*(8*k+1) + loss - scores[x] - scores[y] - scores[z]
                require(slack > 0, ("geometry", k, x, y, z))
                rows.append(slack)
    return len(rows), min(rows)


def convex_margin(k):
    def value(x):
        return x*(4*k+x)
    b = 3*k//2
    a = 4*k+1-b
    reference = value(a) + value(b) + value(9)
    for x in range(a+1):
        for y in range(x+1):
            z = min(y, max(0, 4*k + 10 - x - y))
            total = value(x) + value(y) + value(z)
            require(total <= reference + 8*k*max(0, x+y-4*k-1),
                    ("convexity", k, x, y, z))
    result = 4*k*(8*k+1) - reference - 12*(15*k-142)
    require(result > 0, ("margin", k))
    return result


if __name__ == "__main__":
    convex = [convex_margin(k) for k in range(16, 23)]
    require(convex == [6, 14, 74, 110, 202, 266, 390], ("convex margins", convex))
    boundaries()
    assignment()
    weighted_paths()
    actual = [margin(k) for k in range(5, 16)]
    expect = [(286, 4), (453, 2), (673, 4), (953, 8), (1299, 4), (1718, 8),
              (2217, 4), (2802, 12), (3480, 12), (4258, 22), (5142, 44)]
    require(actual == expect, ("size triples and minimum margins", actual))
    print("PASS: boundary, insertion, weighted path and core arithmetic checks")
    print("k=5..15 (size triples, minimum margin):", actual)
    print("k=16..22 convex margins:", convex)
