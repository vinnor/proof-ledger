#!/usr/bin/env python3
"""Exact 11-vertex exclusion certificate; no tests of random existence."""
import sys
from itertools import combinations


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def delta(A, B, C):
    parts = (A, B, C)
    return (
        ''.join(labels for labels, _ in parts),
        set.union(*(arcs for _, arcs in parts))
        | {(u, v) for i in range(3) for u in parts[i][0]
           for v in parts[(i + 1) % 3][0]},
    )


def one(label):
    return label, set()


def triangle(labels):
    return delta(*map(one, labels))


TRIPLES = ('abc', 'DEF', '123')
LABELS, ARCS = delta(
    delta(triangle(TRIPLES[0]), triangle(TRIPLES[1]), one('w')),
    triangle(TRIPLES[2]), one('z'),
)
N = len(LABELS)
FULL = (1 << N) - 1
OUT = [sum(1 << j for j, b in enumerate(LABELS) if (a, b) in ARCS)
       for a in LABELS]
FIRST = {LABELS.index(b): 1 << LABELS.index(a)
         for a, *rest in TRIPLES for b in rest}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def components(G, mask):
    while mask:
        frontier = mask & -mask
        component = 0
        while frontier:
            bit = frontier & -frontier
            component |= bit
            frontier = (frontier | G[bit.bit_length() - 1]) & mask & ~component
        yield component
        mask ^= component


def fan_test(G, used, links):
    # Simple paths joining two previous neighbors in a component must
    # remain in the neighborhood, which induces a tree in that component.
    if links.bit_count() < 2:
        return True
    for C in components(G, used):
        S = C & links
        if S.bit_count() < 2:
            continue
        if sum((G[i] & S).bit_count() for i in bits(S)) != 2 * (S.bit_count() - 1):
            return False
        if next(components(G, S)) != S:
            return False
        for D in components(G, C ^ S):
            touched = 0
            for i in bits(D):
                touched |= G[i] & S
            if touched.bit_count() > 1:
                return False
    return True


def layer_test(order, G, count):
    def adj(i, j):
        return bool(G[order[i]] & (1 << order[j]))

    triangles = [(a, b, c) for a, b, c in combinations(range(N), 3)
                 if adj(a, b) and adj(b, c) and adj(a, c)]
    layer_feasible = False
    # A cut bit marks a boundary after its position (0 through N-2).
    for cuts in range(1 << (N - 1)):
        L = [(cuts & ((1 << i) - 1)).bit_count() for i in range(N)]
        if not all(L[a] == L[b] < L[c] for a, b, c in triangles):
            continue
        layer_feasible = True
        count[2] += 1
        unique = not any(
            sum(adj(v, u) and L[v] < L[u] == layer for u in range(v + 1, N)) > 1
            for v in range(N) for layer in set(L)
        )
        strict = weak = True
        for x, p, y in triangles:
            X = [L[u] for u in range(p + 1, y) if L[p] < L[u] < L[y] and adj(x, u)]
            P = [L[u] for u in range(p + 1, y) if L[p] < L[u] < L[y] and adj(p, u)]
            if X and P:
                strict &= max(X) < min(P)
                weak &= max(X) <= min(P)
        count[3] += unique
        count[4] += strict
        count[5] += unique and weak
        count[6] += unique and strict
    count[1] += layer_feasible


def visit(order, G, used, count):
    if used == FULL:
        count[0] += 1
        layer_test(order, G, count)
        return
    for v in bits(FULL ^ used):
        if v in FIRST and not FIRST[v] & used:
            continue
        links = OUT[v] & used
        if fan_test(G, used, links):
            next_G = G.copy()
            next_G[v] = links
            for u in bits(links):
                next_G[u] |= 1 << v
            visit(order + (v,), next_G, used | (1 << v), count)


def main():
    if sys.flags.optimize or len(sys.argv) != 1:
        raise SystemExit('usage: python3 verify.py (no optimization or arguments)')
    check(N == len(set(LABELS)) == 11 and len(ARCS) == 55, 'wrong pattern size')
    check(all(((a, b) in ARCS) != ((b, a) in ARCS) for a, b in combinations(LABELS, 2)),
          'pattern not a tournament')
    for triple in TRIPLES:
        rotation = dict(zip(triple, triple[1:] + triple[:1]))
        check({(rotation.get(a, a), rotation.get(b, b)) for a, b in ARCS} == ARCS,
              'normalizing rotation is not an automorphism')
    count = [0] * 7
    visit((), [0] * N, 0, count)
    check(count == [185, 33, 320, 92, 160, 26, 0], ('wrong certificate counts', count))
    print('Fan orders; layer-feasible orders; layerings:', *count[:3])
    print('Uniqueness only; strict prefix only; both with ties; both strict:', *count[3:])
    print('PASS: zero feasible order/layering pairs for the 11-vertex pattern')


if __name__ == '__main__':
    main()
