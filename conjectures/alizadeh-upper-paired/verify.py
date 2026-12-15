"""Exact controls for the Alizadeh-Gozupek question. Python 3.12+, stdlib.
Small exhaustive controls and finite tests; the general proof is in paper.tex.
"""
from collections import Counter
from functools import cache


def require(test):
    if not test:
        raise AssertionError("failed certificate check")


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask ^= x


def mask(vertices):
    z = 0
    for i in vertices:
        z |= 1 << i
    return z


def union(g, s):
    z = 0
    for i in bits(s):
        z |= g[i]
    return z


def basic(g):
    n = len(g)
    allv = (1 << n) - 1
    for i, ni in enumerate(g):
        require(ni and not ni & ((1 << i) | ~allv))
        for j in bits(ni):
            require(g[j] & (1 << i))
            require(not g[j] & ni)
    reached = 1
    frontier = 1
    while frontier:
        frontier = union(g, frontier) & ~reached
        reached |= frontier
    require(reached == allv)


def build(h, L):
    # Index is h*(2*L) + c*L + ell, with ell starting at zero.
    k = len(h) * 2 * L
    g = [0] * (3 * k)
    for i in range(k):
        for j in range(k):
            if h[i // (2*L)] >> (j // (2*L)) & 1:
                g[i] |= (1 << j) | (1 << (j+k))
                g[i+k] |= 1 << j
            if (i // L ^ j // L) & 1:
                g[i+2*k] |= 1 << (j+2*k)
        g[i+k] |= 1 << (i+2*k)
        g[i+2*k] |= 1 << (i+k)
    return g


def small_controls():
    # Exhaust all proper subset deletions; rematching is unrestricted.
    def numbers(g):
        allv = (1 << len(g)) - 1

        @cache
        def matched(s):
            if not s:
                return True
            i = next(bits(s))
            return any(matched(s ^ (1 << i) ^ (1 << j))
                       for j in bits(s & g[i]))

        dom = {s for s in range(1, allv + 1) if s | union(g, s) == allv}
        pair = {s for s in dom if matched(s)}

        def minimal(family):
            return {s for s in family
                    if not any(t != s and (t & s) == t for t in family)}

        md, mp = minimal(dom), minimal(pair)
        # Ordinary minimality has an alternative closed-witness test.
        closed = [neighbors | (1 << i) for i, neighbors in enumerate(g)]
        for s in dom:
            private = all(any((z & s) == (1 << i) for z in closed) for i in bits(s))
            require(private == (s in md))
        return max(map(int.bit_count, md)), max(map(int.bit_count, mp)), pair, mp

    def cycle(n):
        return [mask([(i-1) % n, (i+1) % n]) for i in range(n)]

    k2 = [2, 1]
    c5 = cycle(5)
    require(numbers(k2)[:2] == (1, 2))
    require(numbers(c5)[:2] == (2, 4))
    require(numbers(k2 + [s << 2 for s in c5])[:2] == (3, 6))
    require(numbers(cycle(4))[:2] == (2, 2))
    # C5's induced P4 is minimal paired despite having extra edges.
    require(15 in numbers(c5)[3])
    # On P4, deleting either of the matching edges' vertex pairs fails,
    # but retaining just the middle edge works after rematching.
    d, p, family, minima = numbers([2, 5, 10, 4])
    require((d, p) == (2, 2))
    require({6, 15} <= family and not {3, 12} & family)
    require(6 in minima and 15 not in minima)
    # A nonexpanding replacement H = C5 breaks the large construction.
    g = build(c5, 1)
    basic(g)
    independent = mask([0, 1, 4, 5, 11, 15] + list(range(20, 30, 2)))
    require(independent.bit_count() == 11 > len(g) // 3)
    require(not union(g, independent) & independent)


def main():
    small_controls()
    labels = [x for x in range(32) if x.bit_count() % 2 == 0]
    h = [mask(j for j, y in enumerate(labels) if (x ^ y).bit_count() == 4)
         for x in labels]
    basic(h)
    require(len(h) == 16 and all(z.bit_count() == 5 for z in h))
    # Drop the fifth bit, whose value is forced by even parity.
    # Row adjacency becomes four-bit Hamming distance three or four.
    keys = [x & 15 for x in labels]
    require(sorted(keys) == list(range(16)))
    for i, x in enumerate(keys):
        require(h[i] == mask(j for j, y in enumerate(keys)
                             if (x ^ y).bit_count() in (3, 4)))
    counts = Counter()
    independent = []
    for s in range(1 << 16):
        y = union(h, s)
        if s & y:
            continue
        r = s.bit_count()
        counts[r, y.bit_count()] += 1
        independent.append((s, y))
        if r:
            require(5 * y.bit_count() >= 11 * r)
            require(y.bit_count() >= 2*r + 1)

    require(len(independent) == 393)
    require(counts == {(0, 0): 1, (1, 5): 16, (2, 8): 80, (3, 10): 160,
                       (4, 11): 80, (4, 12): 40, (5, 11): 16})
    print("PASS: small controls; 65536 row subsets, 393 independent including empty.")
    for L, edges in [(20, 295040), (21, 325248)]:
        check_instance(h, labels, L, edges, independent)


def check_instance(h, labels, L, edges, independent):
    require(5 * L - 17 >= 18)
    g = build(h, L)
    basic(g)
    k = 32 * L
    require(len(g) == 96 * L)
    require(sum(v.bit_count() for v in g) == 2 * edges)
    a = (1 << k) - 1
    b, x = a << k, a << (2*k)
    require(union(g, b) == a | x)
    require([z.bit_count() for z in g] == [20*L]*k + [10*L+1]*k + [16*L+1]*k)
    # Explicit perfect matching, X-forced B, and witness capacities.
    images = []
    for i in range(k):
        row, offset = divmod(i, 2*L)
        j = labels.index(labels[row] ^ 15) * (2*L) + offset
        require(g[k+i] & (1 << j))
        images.append(j)
        require(g[2*k+i] & (a | b) == 1 << (k+i))
        require(g[k+i] & (b | x) == 1 << (2*k+i))
        require(g[i] == g[row*2*L])
        require(not g[i] & x)
        require(g[i] & a == (g[i] & b) >> k)
        require(g[i] & a == mask(t for t in range(k)
                                if (labels[row] ^ labels[t//(2*L)]).bit_count() == 4))
        require(g[2*k+i] & x == mask(2*k+t for t in range(k)
                                     if (t//L) % 2 != (i//L) % 2))
    require(sorted(images) == list(range(k)))
    require(len({z & b for z in g[:k]}) == 16)
    require(len({z & x for z in g[2*k:]}) == 2)
    # For each independent row set, project the A-to-B neighborhood to
    # indices, then intersect with each possible X side-neighborhood.
    for rows, neighbors in independent:
        if not rows:
            continue
        adjacent = (union(g, mask(r*2*L for r in bits(rows))) & b) >> k
        for c in (0, 1):
            across = (g[2*k+c*L] & x) >> (2*k)
            block = adjacent & across
            size = block.bit_count()
            require(size == L * neighbors.bit_count())
            require(size - 1 >= 2 * L * rows.bit_count() + 18)
            if rows.bit_count() == 1:
                require(size == 5 * L and size - 17 >= 18)
    print(f"PASS: L={L}, n={3*k}, edges={edges}, |B|={k}, |P|={2*k}; "
          "matching, neighborhoods and block bounds.")


if __name__ == "__main__":
    main()
