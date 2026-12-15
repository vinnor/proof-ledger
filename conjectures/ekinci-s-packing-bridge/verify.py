#!/usr/bin/env python3
"""Independent direct-label check for the bridge counterexample.
Python 3.12 standard library. The subset recursion uses only graph
shortest-path distances and the strict distance rule.
"""
from collections import deque


def require(test, context):
    if not test:
        raise RuntimeError(context)


def distances(edges):
    adj = [set() for _ in range(12)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    result = []
    for u in range(12):
        row = [None] * 12  # None is infinite
        row[u] = 0
        todo = deque([u])
        while todo:
            v = todo.popleft()
            for w in adj[v]:
                if row[w] is None:
                    row[w] = row[v] + 1
                    todo.append(w)
        result.append(row)
    return result


def valid(D, S, colors):
    return (len(colors) == len(D)
            and all(1 <= c <= len(S) for c in colors)
            and all(colors[u] != colors[v] or D[u][v] is None
                    or D[u][v] > S[colors[u] - 1]
                    for u in range(len(D)) for v in range(u)))


def feasible(D, S):
    # Enumerate every possible vertex subset for each label via subset DP.
    # A mask is reachable iff it is exactly the union of disjoint valid
    # classes chosen so far. Empty classes are allowed. No symmetry rules.
    n = len(D)
    full = (1 << n) - 1
    reachable = {0}
    for radius in S:
        choices = []
        for mask in range(full + 1):
            vertices = [i for i in range(n) if mask & (1 << i)]
            if all(D[i][j] is None or D[i][j] > radius
                   for i in vertices for j in vertices if i < j):
                choices.append(mask)
        reachable = {a | b for a in reachable for b in choices if not (a & b)}
    return full in reachable


def main():
    paths = [(i, i + 1) for i in range(11) if i != 5]
    H = distances(paths)
    G = distances(paths + [(1, 7)])
    require(all(H[i][6 + j] is None for i in range(6) for j in range(6)),
            "deletion should disconnect")
    require(all(G[i][6 + j] == abs(i - 1) + 1 + abs(j - 1)
                for i in range(6) for j in range(6)), "cross distances")
    require(max(map(max, G)) == 9, "diameter")
    seq = (2, 4) + (9,) * 10
    side = (2, 1, 3, 4, 1, 2)
    require(valid(H, seq[:4], side + side), "witness after deletion")
    require(not valid(G, seq[:4], side + side), "bridge conflict")
    require(valid(G, seq[:8], side + (5, 6, 7, 8, 1, 2)), "joined witness")
    # The one-radius control gives two equal tail labels at distance 9.
    loose = (2, 4) + (8,) * 10
    control = (1, 4, 5, 1, 2, 3, 1, 6, 7, 1, 2, 3)
    require(valid(G, loose[:7], control), "radius-8 witness")
    require(not valid(G, seq[:7], control), "distance 9 must fail at radius 9")
    for label, D, S, optimum in (
            ("G-e", H, seq, 4), ("G", G, seq, 8),
            ("G-e with radius-8 tail", H, loose, 4),
            ("G with radius-8 tail", G, loose, 7)):
        require(not feasible(D, S[:optimum - 1]), label + " unexpected coloring")
        require(feasible(D, S[:optimum]), label + " missing coloring")
        print(label + ": exact chi =", optimum)
    print("PASS: witnesses, distances, strict threshold, exact optima")


if __name__ == "__main__":
    main()
