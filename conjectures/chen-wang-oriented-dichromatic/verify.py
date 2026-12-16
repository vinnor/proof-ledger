"""Exact finite controls for the written argument, not a proof of the theorem.
Run: python3 -I -B -S verify.py. Uses only the Python standard library.
"""
from functools import lru_cache
from itertools import combinations, permutations, product


def require(p):
    if not p:
        raise AssertionError("control failed")


def orient(n, backs):
    back = {tuple(sorted(e)) for e in backs}
    require(all(0 <= i < j < n for i, j in back))
    return [[int(i != j and ((i < j) != (tuple(sorted((i, j))) in back)))
             for j in range(n)] for i in range(n)]


def cycles(t):
    return [s for s in combinations(range(len(t)), 3)
            if all(sum(t[i][j] for j in s) == 1 for i in s)]


def two(t):
    # Direct two-color feasibility by branching on directed triangles.
    edges = cycles(t)

    def visit(col):
        while True:
            todo = []
            for e in edges:
                vals = {col[v] for v in e if col[v] != -1}
                if len(vals) == 2:
                    continue
                unset = [v for v in e if col[v] == -1]
                if not unset:
                    return False
                if len(unset) == 1:
                    col[unset[0]] = 1 - next(iter(vals))
                    break
                todo.append(unset)
            else:
                if not todo:
                    return True
                v = min(todo, key=len)[0]
                for bit in [0, 1]:
                    child = col[:]
                    child[v] = bit
                    if visit(child):
                        return True
                return False

    return visit([-1] * len(t))


def restricted(t, seq):
    return [[t[i][j] for j in seq] for i in seq]


def controls():
    # S3: two directed triangles, directed join, final apex.
    s = orient(7, [(0, 2), (3, 5), (0, 6), (1, 6), (2, 6)])
    require(not two(s))
    require(not two_transitive(7, {(0, 2), (3, 5), (0, 6), (1, 6), (2, 6)}))
    require(two(restricted(s, range(6))))
    require(two_transitive(6, {(0, 2), (3, 5)}))
    # An unprotected odd cycle need not obstruct two colors.
    require(two(orient(3, [(0, 1), (0, 2), (1, 2)])))

    # Exhaust all 5-vertex orders for the protected-edge implication.
    pairs = list(combinations(range(5), 2))
    found = 0
    for mask in range(1 << len(pairs)):
        t = orient(5, [p for i, p in enumerate(pairs) if mask >> i & 1])
        mids = [1, 2, 3]
        require(two(t) == two_transitive(5, {p for i, p in enumerate(pairs) if mask >> i & 1}))
        if (t[4][0] and all(t[0][x] and t[x][4] for x in mids)
                and cycles(restricted(t, mids))):
            found += 1
            # Equal endpoint colors: fix both to 0 by exchanging colors.
            for bits in product([0, 1], repeat=3):
                c = (0,) + bits + (0,)
                require(any(len({c[v] for v in e}) == 1 for e in cycles(t)))
    require(found == 2)

    # Two same-parity contacts, taking either outside wing, all possible
    # lists of central body indices up through even path length six.
    # Other wing is a fresh 7-vertex S3. Four fixed gap triangles occur
    # between the five bodies and a fifth protects the two wing contacts.
    total = 0
    for length in (0, 2, 4, 6):
        for word in product(range(3), repeat=length+1):
            if any(a == b for a, b in zip(word, word[1:])):
                continue
            for trigger in (0, 4):
                order, back, vertices = [], [], {}

                def triangle():
                    i = len(order)
                    order.extend([None] * 3)
                    back.append((i, i+2))

                for body in range(5):
                    if body:
                        triangle()
                    if body == trigger:
                        y = len(order)
                        order.append(None)
                        triangle()
                        z = len(order)
                        order.append(None)
                    elif body in (0, 4):
                        other = list(range(len(order), len(order)+7))
                        order.extend([None]*7)
                        back.extend((other[i], other[j])
                                    for i, j in combinations(range(7), 2) if s[j][i])
                    else:
                        for a, p in enumerate(word):
                            if p+1 == body:
                                vertices[a] = len(order)
                                order.append(a)
                walk = [y] + [vertices[a] for a in range(length+1)] + [z, y]
                back.extend(zip(walk, walk[1:]))
                t = orient(len(order), back)
                w = [i for i in range(len(order)) if i not in other]
                require(not two(restricted(t, w)))
                require(not two(restricted(t, other)))
                require(all(t[i][j] == int(trigger == 0) for i in w for j in other))
                total += 1
    require(total == 510)

    for d in range(1, 2001):
        m = 3*d + 3
        h = 2*(2*m+2)
        w = h + 6*d + 3
        require(5*(w+12*d) + 8 == 150*d + 103)
        require(m-3*d == 3 and w-(h-1+d)-5*d == 4)
        require(w-h+1 == 6*d+4 and h == 12*d+16 and w == 18*d+19)
    print("OK: S3 and negative controls; 1024 ordered tournaments;"
          " 510 parity closures; 2000 parameter checks")


def two_transitive(n, reversed_pairs):
    # A nonempty transitive tournament has a source. Recurse by deleting it.
    out = [0] * n
    for x, y in combinations(range(n), 2):
        i, j = (y, x) if (x, y) in reversed_pairs else (x, y)
        out[i] |= 1 << j

    @lru_cache(None)
    def good(s):
        if not s:
            return True
        for i in range(n):
            if s & (1 << i):
                rest = s ^ (1 << i)
                if rest == rest & out[i]:
                    return good(rest)
        return False

    return any(good(s) and good(((1 << n) - 1) ^ s) for s in range(1 << (n - 1)))


def masks(edges):
    for m in range(1 << len(edges)):
        yield {e for k, e in enumerate(edges) if (m >> k) & 1}


def protected():
    # Endpoints 0,4,8 have all three mutual arcs backward.
    # Gap 123 protects 04 and 08; 567 protects 48. Allow arbitrary
    # interference between the two protectors and between 0 and 567.
    base = {(0, 4), (0, 8), (4, 8), (1, 3), (5, 7)}
    free = [(x, y) for x in range(4) for y in (5, 6, 7)]
    count = 0
    for additional in masks(free):
        require(not two_transitive(9, base | additional))
        count += 1
    for protector in [(1, 3), (5, 7)]:
        require(two_transitive(9, base - {protector}))
    require(count == 4096)
    print('PASS: 4096 completions and two failed-protection controls')


def cross_graph():
    # Three bodies of size two. Check every inter-body graph, including
    # non-induced cycles. Dichromatic mass is not modelled in this control.
    edges = [(x, y) for x, y in combinations(range(6), 2) if x//2 != y//2]
    odd = set()
    for n in (3, 5):
        for p in permutations(range(6), n):
            cycle = frozenset(tuple(sorted((p[k-1], p[k]))) for k in range(n))
            if cycle.issubset(edges):
                odd.add(cycle)
    counts = [0, 0]
    for e in masks(edges):
        bip = any(all(((m >> i) ^ (m >> j)) & 1 for i, j in e)
                  for m in range(32))
        require(bip != any(c <= e for c in odd))
        counts[int(bip)] += 1
    require(counts == [2553, 1543])
    print('PASS: nonbipartite, bipartite', counts)


if __name__ == '__main__':
    controls()
    protected()
    cross_graph()
