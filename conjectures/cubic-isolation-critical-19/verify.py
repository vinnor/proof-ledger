"""Exact finite verification controls for Büyükçolak–Yetgin Problem 19.

Pure Python 3 standard library; zero floating-point operations.
Verifies:
  1. Tight positive examples: Q_3 (8 vertices, i_1 = 2 -> 1 for all 8 deletions)
     and the nonbipartite 16-vertex tight graph J (i_1 = 4 -> 3 for all 16 deletions),
     plus a positive witness and rejected truncated witness for J - 0.
  2. Negative controls: K_4 rejected for containing triangles; the triangle-free cubic
     Möbius ladder M_12 has i_1 = 2 != 12/4 and i_1(M_12 - v) = 2 for every v.
  3. Exhaustive finite boundary/cut-extension tables used in the proof:
     - One-pole core extension table (all 16 exterior colorings);
     - Distinct-endport frozen-core extension table (all 8 colorings of a, b, c);
     - Pendant-square rung extension table (all 4 exterior colorings);
     - 8-vertex bridge block X in the distinct-endport branch;
     - 11-vertex anchored patch (both attachments + rejected 1-vertex witness);
     - 5-vertex quotient-lift boundary states (all 6 states).
"""

from itertools import combinations, product


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v and v not in adj[u],
                f"graph is not simple: {(u, v)}")
        adj[u].add(v)
        adj[v].add(u)
    return adj


def hypotheses(adj):
    if not adj or len(adj) % 4 != 0 or any(len(row) != 3 for row in adj):
        return False
    if any(adj[u] & adj[v] for u, row in enumerate(adj) for v in row):
        return False
    seen = {0}
    while True:
        nxt = seen.union(*(adj[u] for u in seen))
        if nxt == seen:
            return len(seen) == len(adj)
        seen = nxt


def isolates(adj, live, chosen):
    if not chosen <= live:
        return False
    outside = live - chosen.union(*(adj[u] for u in chosen))
    return all(len(adj[u] & outside) <= 1 for u in outside)


def optimum(adj, live):
    for k in range(len(live) + 1):
        if any(isolates(adj, live, set(s)) for s in combinations(sorted(live), k)):
            return k
    raise AssertionError("failed to find an isolating set")


def report(adj, expected_k, expected_deleted):
    require(hypotheses(adj), "expected connected triangle-free cubic graph")
    live = set(range(len(adj)))
    k = optimum(adj, live)
    dels = [optimum(adj, live - {v}) for v in sorted(live)]
    require(k == expected_k and dels == [expected_deleted] * len(adj),
            (len(adj), k, dels))
    return k, dels


def extensions(exterior, n_inner, edges):
    best = -1
    optimal = []
    for inner in product(range(2), repeat=n_inner):
        coloring = exterior + inner
        cost = sum(coloring[u] != coloring[v] for u, v in edges)
        if cost > best:
            best, optimal = cost, []
        if cost == best:
            optimal.append(coloring)
    return best, optimal


def cycle(n, offset=0):
    return [(offset + i, offset + (i + 1) % n) for i in range(n)]


def main():
    # 1. Fixed tight positive controls and negative controls
    cube = graph(8, [(i, i ^ j) for i in range(8) for j in (1, 2, 4) if i < i ^ j])
    j_graph = graph(
        16,
        cycle(8) + cycle(8, 8) + [(1, 5), (3, 7), (9, 13), (11, 15)]
        + [(i, i + 8) for i in (0, 2, 4, 6)],
    )
    m12 = graph(12, cycle(12) + [(i, i + 6) for i in range(6)])

    report(cube, 2, 1)
    report(j_graph, 4, 3)
    k_m12, vals_m12 = report(m12, 2, 2)
    require(4 * k_m12 != len(m12) and all(val == k_m12 for val in vals_m12),
            "non-tight negative control")
    require(not hypotheses(graph(4, combinations(range(4), 2))),
            "accepted K4 with triangles")

    live_j0 = set(range(1, 16))
    require(isolates(j_graph, live_j0, {6, 10, 13}), "rejected J-0 witness")
    require(not isolates(j_graph, live_j0, {6, 10}), "accepted truncated J-0 witness")

    # 2. One-pole core extension table (16 exterior colorings of a, c, b, d)
    for exterior in product(range(2), repeat=4):
        a, c, b, d = exterior
        best, _ = extensions(exterior, 3, [(0, 4), (1, 4), (4, 5), (5, 6), (6, 2), (6, 3)])
        expected = 4 if (a != c and b != d) else (6 if a == c == b == d else 5)
        require(best == expected, ("one-pole core", exterior, best, expected))

    # 3. Distinct-endport frozen-core extension table (8 colorings of a, b, c)
    # Exterior indices: 0=a, 1=b, 2=c; inner indices: 3=P, 4=u, 5=Q.
    # Edges: (a,P), (P,u), (u,Q), (Q,b), (u,c).
    for exterior in product(range(2), repeat=3):
        a, b, c = exterior
        best, opts = extensions(exterior, 3, [(0, 3), (3, 4), (4, 5), (5, 1), (4, 2)])
        if a == b and a != c:
            require(best == 5, ("frozen core opposite", exterior, best))
        elif a != b:
            require(best == 4, ("frozen core mixed", exterior, best))
            # Check that placing u opposite c and P,Q opposite u gives 4 with a crossing leaf
            u_col = 1 - c
            pq_col = c
            cand = (a, b, c, pq_col, u_col, pq_col)
            require(cand in opts, ("frozen core mixed leaf pattern", exterior))
            p_deg = int(a != pq_col) + int(u_col != pq_col)
            q_deg = int(b != pq_col) + int(u_col != pq_col)
            require(min(p_deg, q_deg) == 1, ("expected crossing leaf", exterior))
        else:
            require(best == 4, ("frozen core monochrome", exterior, best))
            require((a, b, c, 1 - a, a, 1 - a) in opts, ("initial pattern optimal", exterior))

    # 4. Pendant-square rung extension table (4 exterior colorings of T, C)
    for exterior in product(range(2), repeat=2):
        best, opts = extensions(
            exterior,
            6,
            [(0, 2), (2, 3), (3, 1), (2, 4), (3, 5), (4, 6), (4, 7), (5, 6), (5, 7)],
        )
        require(
            best == 8 and (
                exterior[0] != exterior[1]
                or any(z[2] == z[3] and z[4] == z[5] and z[2] != z[4] for z in opts)
            ),
            ("pendant rung", exterior),
        )

    # 5. Distinct-endport Subcase 2.3 8-vertex bridge block X = {P,u,Q,c,t,a,z,b} + exit z_b
    # Indices: 0=P, 1=u, 2=Q, 3=c, 4=t, 5=a, 6=z, 7=b, 8=z_b
    x_edges = [
        (0, 1), (0, 5), (1, 2), (1, 3), (2, 7),
        (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (7, 8),
    ]
    x_graph = graph(9, x_edges)
    # Check triangle-freeness and exact degrees inside X
    require(not any(x_graph[u] & x_graph[v] for u in range(9) for v in x_graph[u]),
            "block X has a triangle")
    require([len(x_graph[i]) for i in range(8)] == [2, 3, 2, 3, 2, 3, 3, 3],
            "block X degree mismatch")
    live_x = set(range(9))
    require(
        isolates(x_graph, live_x, {5, 7})
        and live_x - ({5, 7} | x_graph[5] | x_graph[7]) == {1, 3},
        "block X isolation check",
    )
    require(not isolates(x_graph, live_x, {5}), "accepted 1-vertex witness on block X")

    # 6. 11-vertex anchored patch (both attachments + rejected bad witness)
    patch = [
        (0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5), (5, 6),
        (6, 7), (7, 1), (8, 2), (7, 9), (8, 9), (9, 10),
    ]
    for end in (3, 4):
        p_graph = graph(11, patch + [(10, end)])
        live_p = set(range(11))
        require(
            isolates(p_graph, live_p, {1, 2})
            and live_p - ({1, 2} | p_graph[1] | p_graph[2]) == {5, 6, 9, 10},
            ("anchored patch", end),
        )
        require(not isolates(p_graph, live_p, {1}), ("bad anchored witness", end))

    # 7. 5-vertex path quotient-lift boundary states (all 6 states)
    path5 = graph(5, zip(range(4), range(1, 5)))
    for incoming in ({0}, {4}, {0, 4}):
        support = {3 if 0 in incoming else 1}
        for selected in (False, True):
            sel = ({0, 4} if selected else {2}) | support
            require(
                incoming.union(*(path5[u] for u in sel)) == set(range(5))
                and len(sel) == 2 + int(selected),
                ("quotient lift", incoming, selected),
            )

    print(
        "PASS Problem 19 exact controls: Q3 (2->1), J (4->3), M12 (2->2), K4 rejected; "
        "16/8/4/1/2/6 finite tables and rejected witnesses verified."
    )


if __name__ == "__main__":
    main()
