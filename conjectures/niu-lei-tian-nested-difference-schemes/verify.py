"""Exhaustively test literal nesting and every required triple of columns."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run verify.py without -O: the exact checks require assertions.")


def make(r, s):
    h = r // 2
    k = r - 1 - h
    c = h - k
    outer = {(x, y): (0, x, y, (x+y+c) % s)
             for x, y in product(range(s), repeat=2)}
    marked = []
    for a, b in product(range(-h, k+1), repeat=2):
        p = (0, a, b, a+b+c)
        q = tuple(e-min(p) for e in p)
        xy = (a % s, b % s)
        outer[xy] = q
        marked.append(xy)
    assert len(set(marked)) == r*r
    return list(outer.values()), [outer[i] for i in marked]


def check(rows, m):
    assert len(rows) == m*m
    assert all(0 <= z < m for row in rows for z in row)
    target = set(product(range(m), repeat=2))
    for i, j, k in combinations(range(4), 3):
        assert {((t[j]-t[i]) % m, (t[k]-t[i]) % m)
                for t in rows} == target


if __name__ == "__main__":
    pairs = {(r,s) for s in range(2,33) for r in range(2,s+1)}
    pairs.update((r,2*r+1) for r in range(2,65))
    for r,s in sorted(pairs):
        outer, inner = make(r,s)
        check(outer,s)
        check(inner,r)
        assert set(inner) <= set(outer)
    print("PASS:", len(pairs), "order pairs")
