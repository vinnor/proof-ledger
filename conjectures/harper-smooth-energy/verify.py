"""Exact finite arithmetic verification script for Power Saving of Smooth Additive Energy.

Pure Python 3 standard library (`fractions.Fraction`), zero external dependencies.

Verifies:
1. Lemma 1 (Bipartite Graph / BSG Lemma): exhaustive exact check across all 511 nonempty
   bipartite graphs on 3x3 in both additive (Z/3Z) and multiplicative ((Z/7Z)^x subgroup)
   label systems (1,022 graphs total), including exact walk counts and disjointness.
2. Negative & positive squarefree-gcd controls: shows why squarefreeness of q is necessary
   so that gcd(b, q) = g implies gcd(b, q/g) = 1.
3. Exact smooth-number compression checks on S(400, 13) and S(600, 17):
   - Additive energy E_+(A) identity (sums vs differences)
   - Popular-difference cutoff edge count and label count bounds
   - Squarefree radical crossing, heavy divisor q, disjoint-translate bound |C+C|*|B_0| <= |3B|
   - Unit reduction modulo Q = q/g and exact cofactor-inversion reconstruction mod d for
     every divisor d | Q (including the u < d edge case).
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod


def require(test, msg="control failed"):
    if not test:
        raise ArithmeticError(msg)


def factor(m):
    p = 2
    out = []
    while m > 1:
        while m % p == 0:
            m //= p
            out.append(p)
        p += 1
    return out


def crossing(n, t, radical=False):
    factors = factor(n)
    if radical:
        factors = sorted(set(factors))
    h = 1
    for p in factors:
        if h >= t:
            break
        h *= p
    require(n % h == 0, "crossing divisor does not divide n")
    return h


def check_graph_lemma_instance(edges, M, U, V, label, quotient):
    gamma = Fraction(len(edges), M * M)
    N = {v: {u for u in U if (u, v) in edges} for v in V}
    codeg = {(u, w): sum(u in N[v] and w in N[v] for v in V)
             for u in U for w in U}
    bad = {e for e in codeg if codeg[e] * 512 < gamma ** 3 * M}
    eligible = [
        v for v in V
        if 2 * len(N[v]) >= gamma * M
        and 128 * sum(e in bad for e in product(N[v], repeat=2)) <= gamma ** 2 * M * M
    ]
    require(eligible, "no eligible vertex v0 found")
    v0 = eligible[0]
    D = N[v0]
    U1 = {u for u in D if 8 * sum((u, w) in bad for w in D) <= len(D)}
    require(4 * len(U1) >= gamma * M, "U1 size bound failed")
    seen = {}
    for u, w in product(U1, repeat=2):
        diff = quotient(u, w)
        if diff in seen:
            continue
        tuples = {
            (label(u, a), label(t, a), label(t, b), label(w, b))
            for t in D for a in V for b in V
            if {u, t} <= N[a] and {t, w} <= N[b]
        }
        require(2 ** 20 * len(tuples) >= gamma ** 7 * M ** 3, "walk count bound failed")
        require(all(tuples.isdisjoint(S) for S in seen.values()), "label 4-tuples not disjoint")
        seen[diff] = tuples
    require(len(seen) * gamma ** 7 <= 2 ** 20 * M, "difference/quotient bound failed")
    return U1, v0


def verify_graph_controls():
    U = [0, 1, 2]
    units = [1, 2, 4]  # order-3 subgroup of (Z/7Z)^x
    sub = lambda a, b: (a - b) % 3
    mul = lambda a, b: (a * b) % 7
    quo = lambda a, b: (a * pow(b, -1, 7)) % 7
    for mask in range(1, 512):
        E = {(i, j) for i, j in product(U, repeat=2) if mask & (1 << (3 * i + j))}
        check_graph_lemma_instance(E, 3, U, U, sub, sub)
        E2 = {(units[i], units[j]) for i, j in E}
        check_graph_lemma_instance(E2, 3, units, units, mul, quo)

    # Negative & positive squarefree-gcd controls
    require(gcd(12 // gcd(12, 6), 6) > 1, "negative control: nonsquarefree q=12 should leave common factor")
    require(gcd(30 // gcd(30, 6), 6) == 1, "positive control: squarefree q=30 separates units")
    print("[PASS] Lemma 1 exact checks: 1,022 additive & multiplicative graphs + squarefree controls")


def verify_smooth_compression(x_max, y_max, threshold):
    A = {n for n in range(1, x_max + 1) if max(factor(n), default=1) <= y_max}
    E_sum = sum(v * v for v in Counter(a + b for a in A for b in A).values())
    diff_counts = Counter(a - b for a in A for b in A)
    E_diff = sum(v * v for v in diff_counts.values())
    require(E_sum == E_diff, "E_+(A) sum vs difference identity failed")

    # Popular-difference cutoff bounds
    edges = {(a, b) for a in A for b in A if diff_counts[a - b] * 2 * len(A) ** 2 >= E_diff}
    require(len(edges) * 2 * len(A) >= E_diff, "popular edge count bound failed")
    require(len({a - b for a, b in edges}) * E_diff <= 2 * len(A) ** 4, "label count bound failed")

    # Radical pruning and heavy squarefree divisor q
    B = {a for a in A if prod(set(factor(a))) >= threshold}
    pairs = {b: (u, b // u) for b in B for u in [crossing(b, threshold, radical=True)]}
    q = Counter(u for u, _ in pairs.values()).most_common(1)[0][0]
    require(len(factor(q)) == len(set(factor(q))), "heavy divisor q is not squarefree")
    B0 = {b for b in B if b % q == 0}
    sum3 = {a + b + c for a in B for b in B for c in B}

    checked = 0
    for g in {gcd(q, b) for b in B}:
        Q = q // g
        if Q == 1:
            continue
        C = {b % Q for b in B}
        C2 = {(c + d) % Q for c in C for d in C}
        require(len(C2) * len(B0) <= len(sum3), "disjoint translate bound (1) failed")
        for b, (u, v) in pairs.items():
            if gcd(b, q) != g:
                continue
            require(gcd(u, Q) == 1 and gcd(v, Q) == 1, "unit reduction failed")
            require((u * v) % Q in C, "product label not in C")
            for d in range(1, Q + 1):
                if Q % d:
                    continue
                h = crossing(u, d)
                cofactor = u // h
                require(gcd(cofactor, d) == 1, "cofactor not unit mod d")
                require(h % d == (u % d) * pow(cofactor, -1, d) % d, "cofactor inversion failed")
                checked += 1
    require(checked > 0, "no modular divisor checks executed")
    print(f"[PASS] Smooth S({x_max},{y_max}): |A|={len(A)}, E_+={E_sum}, q={q}, {checked} divisor/unit checks")


def main():
    verify_graph_controls()
    verify_smooth_compression(400, 13, 20)
    verify_smooth_compression(600, 17, 25)
    print("ALL SMOOTH ADDITIVE ENERGY EXACT CHECKS PASSED.")


if __name__ == "__main__":
    main()
