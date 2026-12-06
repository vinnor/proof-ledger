#!/usr/bin/env python3
"""Independent exact-arithmetic verification for Problem 3.5 (second question)
of arXiv:2612.04870v1: disproof of R(L(F)) > |E(F)| / 4 for connected simple graphs F.
"""

from collections import defaultdict
from fractions import Fraction
import math


def squarefree_part(n: int) -> tuple[int, int]:
    """Return (r, s) such that n = r^2 * s and s is squarefree."""
    assert n > 0
    r = 1
    s = n
    d = 2
    while d * d <= s:
        while s % (d * d) == 0:
            r *= d
            s //= d * d
        d += 1
    return r, s


def line_graph_randic_exact(n: int, edges: list[tuple[int, int]]) -> dict[int, Fraction]:
    """Return R(L(F)) as an exact dictionary {s: coeff} representing sum_s coeff * sqrt(s),
    where each s is squarefree. Also checks F is simple and connected with |E(F)| >= 2.
    """
    m = len(edges)
    assert m >= 2, "Need at least 2 edges"
    # Check simple
    norm_edges = []
    seen = set()
    adj = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v, f"Invalid edge {(u, v)}"
        key = (min(u, v), max(u, v))
        assert key not in seen, f"Duplicate edge {key}"
        seen.add(key)
        norm_edges.append(key)
        adj[u].append(v)
        adj[v].append(u)
    # Check connected
    vis = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in vis:
                vis.add(y)
                stack.append(y)
    assert len(vis) == n, "Graph F is not connected"

    deg_F = [len(adj[u]) for u in range(n)]
    deg_L = [deg_F[u] + deg_F[v] - 2 for u, v in norm_edges]
    assert all(d > 0 for d in deg_L), "L(F) has isolated vertex"

    # R(L(F)) = sum_{e1 ~ e2 in L(F)} 1 / sqrt(deg_L[e1] * deg_L[e2])
    # Since 1 / sqrt(d1 * d2) = sqrt(s) / (r * s) where d1 * d2 = r^2 * s:
    terms: dict[int, Fraction] = defaultdict(Fraction)
    for i in range(m):
        u1, v1 = norm_edges[i]
        for j in range(i + 1, m):
            u2, v2 = norm_edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                r, s = squarefree_part(deg_L[i] * deg_L[j])
                terms[s] += Fraction(1, r * s)
    return {s: c for s, c in terms.items() if c != 0}


def build_counterexample_graph(s: int, k: int, p: int) -> tuple[int, list[tuple[int, int]]]:
    """Explicitly construct F(s, k, p) for small parameters."""
    n = s + k + 2 * k * p
    edges = []
    for j in range(s):
        for i in range(k):
            edges.append((j, s + i))
    for i in range(k):
        for t in range(p):
            a = s + k + i * p + t
            b = s + k + k * p + i * p + t
            edges.append((s + i, a))
            edges.append((a, b))
    return n, edges


def formula_randic_exact(s: int, k: int, p: int) -> dict[int, Fraction]:
    """Exact closed-form symbolic value of R(L(F(s, k, p))) as {sqfree: Fraction}."""
    assert s >= 1 and k >= 2 and p >= 1
    D1 = k + s + p - 2
    D2 = s + p
    terms: dict[int, Fraction] = defaultdict(Fraction)
    # 1. W-side and V-side (WV-WV) edges:
    #    s * k*(k-1)/2 / D1 + k * s*(s-1)/2 / D1
    terms[1] += Fraction(s * k * (k - 1) + k * s * (s - 1), 2 * D1)
    # 2. V-side (VA-VA) edges: k * p*(p-1)/2 / D2
    terms[1] += Fraction(k * p * (p - 1), 2 * D2)
    # 3. V-side (WV-VA) edges: k * s * p / sqrt(D1 * D2)
    r12, s12 = squarefree_part(D1 * D2)
    terms[s12] += Fraction(k * s * p, r12 * s12)
    # 4. A-side (VA-AB) edges: k * p / sqrt(D2)
    r2, s2 = squarefree_part(D2)
    terms[s2] += Fraction(k * p, r2 * s2)
    return {sq: c for sq, c in terms.items() if c != 0}


def verify_published_examples() -> None:
    # P3: 0-1-2
    r_p3 = line_graph_randic_exact(3, [(0, 1), (1, 2)])
    assert r_p3 == {1: Fraction(1, 1)}, f"P3 mismatch: {r_p3}"
    assert r_p3[1] > Fraction(2, 4)

    # P4: 0-1-2-3 -> R(L(P4)) = sqrt(2)
    r_p4 = line_graph_randic_exact(4, [(0, 1), (1, 2), (2, 3)])
    assert r_p4 == {2: Fraction(1, 1)}, f"P4 mismatch: {r_p4}"
    assert r_p4[2] ** 2 * 2 > Fraction(3, 4) ** 2

    # K_{1,3}: 0 connected to 1,2,3 -> R(L(K_{1,3})) = 3/2
    r_k13 = line_graph_randic_exact(4, [(0, 1), (0, 2), (0, 3)])
    assert r_k13 == {1: Fraction(3, 2)}, f"K1_3 mismatch: {r_k13}"
    assert r_k13[1] > Fraction(3, 4)

    # C4: 0-1-2-3-0 -> R(L(C4)) = 2
    r_c4 = line_graph_randic_exact(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    assert r_c4 == {1: Fraction(2, 1)}, f"C4 mismatch: {r_c4}"
    assert r_c4[1] > Fraction(4, 4)

    # K4: complete graph on 4 vertices -> R(L(K4)) = 3
    k4_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    r_k4 = line_graph_randic_exact(4, k4_edges)
    assert r_k4 == {1: Fraction(3, 1)}, f"K4 mismatch: {r_k4}"
    assert r_k4[1] > Fraction(6, 4)


def verify_formula_against_explicit() -> None:
    count = 0
    for s in (1, 2, 3):
        for k in (2, 3, 4):
            for p in (1, 2, 3):
                n, edges = build_counterexample_graph(s, k, p)
                assert len(edges) == k * (s + 2 * p)
                r_direct = line_graph_randic_exact(n, edges)
                r_form = formula_randic_exact(s, k, p)
                assert r_direct == r_form, f"Mismatch at {(s, k, p)}: {r_direct} vs {r_form}"
                count += 1
    assert count == 27


def verify_counterexample(s: int, k: int, p: int) -> tuple[int, Fraction, Fraction]:
    D1 = k + s + p - 2
    D2 = s + p
    a = math.isqrt(D2)
    b = math.isqrt(D1)
    assert a * a == D2, f"D2={D2} is not a perfect square"
    assert b * b == D1, f"D1={D1} is not a perfect square"
    terms = formula_randic_exact(s, k, p)
    assert set(terms.keys()) == {1}, f"Expected rational R, got {terms}"
    R = terms[1]
    m = k * (s + 2 * p)
    bound = Fraction(m, 4)
    assert R < bound, f"Not a counterexample: R={R} >= m/4={bound}"
    return m, R, R - bound


def main() -> None:
    verify_published_examples()
    print("[OK] Published examples verified (exact): P3=1, P4=sqrt(2), K1_3=3/2, C4=2, K4=3.")

    verify_formula_against_explicit()
    print("[OK] Closed-form R(L(F(s,k,p))) matches explicit L(F) on all 27 small cases (s in 1..3, k in 2..4, p in 1..3).")

    # Primary Lean witness: (s, k, p) = (400, 998402, 1200), D2 = 40^2, D1 = 1000^2
    m1, R1, diff1 = verify_counterexample(400, 998402, 1200)
    print(
        f"[OK] Primary counterexample F(400, 998402, 1200): "
        f"|E(F)| = {m1}, R(L(F)) = {R1} ({float(R1):.6f}), "
        f"|E(F)|/4 = {m1 // 4}, R - |E(F)|/4 = {diff1} ({float(diff1):.6f} < 0), "
        f"R/|E(F)| = {float(R1)/m1:.10f} < 0.25."
    )

    # Smaller rational witness: (s, k, p) = (324, 373250, 972), D2 = 36^2, D1 = 612^2
    m2, R2, diff2 = verify_counterexample(324, 373250, 972)
    print(
        f"[OK] Smaller rational counterexample F(324, 373250, 972): "
        f"|E(F)| = {m2}, R(L(F)) = {R2} ({float(R2):.6f}), "
        f"R - |E(F)|/4 = {diff2} ({float(diff2):.6f} < 0), "
        f"R/|E(F)| = {float(R2)/m2:.10f} < 0.25."
    )

    # Exact asymptotic check at x = 1/3: f(1/3) = (1/9 + 1/3 + 1) / (2*(1/9 + 1 + 2)) = 13/56 < 1/4
    x = Fraction(1, 3)
    fx = (x * x + x + 1) / (2 * (x * x + 3 * x + 2))
    assert fx == Fraction(13, 56) and fx < Fraction(1, 4)
    print(f"[OK] Asymptotic ratio f(1/3) = {fx} = {float(fx):.10f} < 1/4 (infimum sqrt(3) - 3/2 approx {math.sqrt(3) - 1.5:.10f}).")


if __name__ == "__main__":
    main()
