"""Finite exact checks for Soroko's rank locus. No external dependencies."""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def endpoint(h, k, v):
    require(2 <= h <= k and 2 <= v <= h + k, "rank parameters")
    i = h + k - v
    if i == 0:
        return 0
    if i <= 2 * (h - 1):
        return 1 + (i * i) // 4
    return 1 + (h - 1) * (i - h + 1)


def check_arithmetic():
    count = 0
    for h in range(2, 14):
        for k in range(h, 19):
            for v in range(2, h + k + 1):
                i = h + k - v
                # Start with possible closure/intersection ranks, not a split at i/2.
                products = [(h - r + 1) * (b - 1)
                            for r in range(2, min(h, v) + 1)
                            for b in range(2, k - v + r + 1)]
                computed = 0 if i == 0 else 1 + max(products, default=0)
                require(computed == endpoint(h, k, v), "rank-budget mismatch")
                require(bool(products) == (i >= 2), "positive-factor feasibility")
                count += 1
    # Explicit controls where common shifted, uncapped or unrounded answers differ.
    require([endpoint(3, 7, v) for v in range(10, 1, -1)]
            == [0, 1, 2, 3, 5, 7, 9, 11, 13], "breakpoint row")
    require(endpoint(3, 7, 2) != 1 + 8 * 8 // 4, "drop smaller cap")
    require(endpoint(6, 6, 7) != 1 + (25 + 3) // 4, "ceil vs floor")
    require(endpoint(4, 5, 2) == 13, "ordinary vs reduced")
    return count


def fold(words):
    """Fold an inverse-labelled bouquet of word loops. Vertex zero is the base."""
    parent = [0]
    edges = []
    for word in words:
        v = 0
        for j, label in enumerate(word):
            require(label.isascii() and label.isalpha(), "signed letter")
            if j + 1 < len(word):
                w = len(parent)
                parent.append(w)
            else:
                w = 0
            edges.extend(((v, label, w), (w, label.swapcase(), v)))
            v = w

    def root(v):
        while v != parent[v]:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    while True:
        delta = {}
        for v, label, w in edges:
            v, w = root(v), root(w)
            key = (v, label)
            if key in delta and root(delta[key]) != w:
                z = root(delta[key])
                parent[max(z, w)] = min(z, w)
                break
            delta[key] = w
        else:
            break
    automaton = {root(v): {} for v in range(len(parent))}
    for (v, label), w in delta.items():
        automaton[v][label] = w
    for v in automaton:
        for label, w in automaton[v].items():
            require(automaton[w][label.swapcase()] == v, "inverse edge")
    return automaton


def rank(automaton):
    oriented_edges = sum(map(len, automaton.values()))
    require(oriented_edges % 2 == 0, "edge pairing")
    return 1 + oriented_edges // 2 - len(automaton)


def component(g, h, source):
    """Rank in a single connected component of the labelled fibre product."""
    seen = {source}
    queue = [source]
    oriented_edges = 0
    while queue:
        x, y = queue.pop()
        for letter in g[x].keys() & h[y].keys():
            dest = (g[x][letter], h[y][letter])
            oriented_edges += 1
            if dest not in seen:
                seen.add(dest)
                queue.append(dest)
    require(oriented_edges % 2 == 0, "product edge pairing")
    return seen, 1 + oriented_edges // 2 - len(seen)


def check_example(H, K, expect):
    ah, ak = fold(H), fold(K)
    _, c = component(ah, ak, (0, 0))
    h, k, v = rank(ah), rank(ak), rank(fold(H + K))
    require((h, k, v, c) == expect, "word-example ranks")
    require(c <= endpoint(min(h, k), max(h, k), v), "example outside locus")
    return ah, ak


def cyclic_kernel(a, b, m):
    # Kernel of exponent sum in a modulo m in F(a,b).
    return [a * m] + [a * j + b + a.upper() * j for j in range(m)]


def check_graphs():
    check_example(["a", "b"], ["c", "d"], (2, 2, 4, 0))
    check_example(["a", "b"], ["b", "c"], (2, 2, 3, 1))
    check_example(["a", "b"], ["a", "b"], (2, 2, 2, 2))
    p, q = check_example(["a", "b"], ["caC", "cbC"], (2, 2, 4, 0))
    # Identity component trivial; a different component has rank two.
    pending = {(x, y) for x in p for y in q}
    ranks = []
    while pending:
        vertices, c = component(p, q, min(pending))
        pending -= vertices
        ranks.append(c)
    require(max(ranks) == 2, "nonbased component control")
    count = 4
    for m in range(2, 6):
        for n in range(m, 6):
            # H and K are kernels of independent cyclic quotient maps.
            # They contain b and a respectively; the intersection has index mn.
            check_example(cyclic_kernel("a", "b", m), cyclic_kernel("b", "a", n),
                          (m + 1, n + 1, 2, m * n + 1))
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print("[OK] %d bounded rank budgets; %d based subgroup examples"
          % (check_arithmetic(), check_graphs()))
