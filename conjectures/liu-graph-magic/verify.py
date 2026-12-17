#!/usr/bin/env python3
"""Exact finite controls for the incidence proof, not a proof of its geometric step."""
import sys
from itertools import combinations
from fractions import Fraction as F
from math import comb, prod, factorial
from collections import defaultdict


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def masks(n):
    return range(1, 1 << n)


def subedges(E, A):
    return [e for e in E if e & A == e]


def rank(n, E):
    parts = [1 << j for j in range(n)]
    for e in E:
        hit = [p for p in parts if p & e]
        parts = [p for p in parts if not p & e] + [sum(hit)]
    return n - len(parts)


def edge_h(n, E, sets, a, d):
    # Contract slots by linear Hall. Testing the full selected edge set suffices:
    # deleting one chosen edge lowers the rank by at most one.
    tests = []
    for mask in range(1 << len(a)):
        ids = [i for i in range(len(a)) if mask >> i & 1]
        extra = [e for i in ids for e in subedges(E, sets[i])]
        need = sum(a[i] for i in ids)
        if rank(n, extra) < need:
            return None
        tests.append((extra, need))
    q = d - sum(a)
    h = [0] * (q + 1)
    for f in range(q + 1):
        for edges in combinations(E, f):
            if all(rank(n, list(edges) + ext) >= f + need for ext, need in tests):
                for k in range(f, q + 1):
                    h[k] += (-1)**(k-f) * comb(q-f, k-f)
    require(min(h) >= 0 and h[0] == 1, ("edge coefficients", sets, a, h))
    return h


def coeff(poly, j):
    return poly[j] if 0 <= j < len(poly) else 0


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r


def H(a, y):
    p = [F(1, factorial(a))]
    for j in range(a):
        p = mul(p, [j, y-j])
    return p


def Q(b, y):
    p = [F(0)] * (b+1)
    for a in range(1, b+1):
        for j, z in enumerate(H(a, y)):
            p[b-a+j] += comb(b-1, a-1) * z
    require(min(p) >= 0 and p[1] == F(y, b), ("Q", b, y, p))
    return p


def profiles(support, budget):
    if not support:
        yield ()
        return
    upper = min(support[0].bit_count()-1, budget-len(support)+1)
    for head in range(1, upper+1):
        for tail in profiles(support[1:], budget-head):
            yield (head,) + tail


def decomposed(n, G, Y):
    d = rank(n, G)
    E = [e for e in G for _ in range(Y[e])]
    sets = [I for I in Y if I.bit_count() >= 3]
    groups = defaultdict(dict)
    for s in range(min(d, len(sets))+1):
        for support in combinations(sets, s):
            for a in profiles(support, d):
                h = edge_h(n, E, support, a, d)
                if h is not None:
                    groups[support][a] = h
    result = [F(0)] * (d+1)
    direct = [F(0)] * (d+1)
    count = 0
    for S, rows in groups.items():
        C = {}
        for a in sorted(rows, key=sum, reverse=True):
            # Invert (4), then independently rebuild via its forward recurrence.
            y = [Y[I] for I in S]
            h = rows[a]
            C[a] = [sum((-1)**(sum(b)-sum(a)) * coeff(hb, k-sum(b)+sum(a))
                        * prod(comb(j-1,i-1) for i,j in zip(a,b))
                        for b,hb in rows.items() if all(i<=j for i,j in zip(a,b)))
                    for k in range(len(h))]
            require(min(C[a]) >= 0 and C[a][0] == 1, ("inversion", S, a, C[a]))
            count += len(h)
            for k, v in enumerate(h):
                forward = sum(coeff(cb,k-sum(b)+sum(a))
                                * prod(comb(j-1,i-1) for i,j in zip(a,b))
                                for b,cb in C.items() if all(i<=j for i,j in zip(a,b)))
                require(v == forward, ("forward", S, a, k, v, forward))
            p, q = h, C[a]
            for i, w in zip(a,y):
                p = mul(p,H(i,w))
                q = mul(q,Q(i,w))
            for j in range(d+1):
                result[j] += q[j]
                direct[j] += p[j]
    require(result == direct and min(result) >= 0 and result[0] == 1,
            ("regrouping", result, direct))
    return result, count


def lattice(n, Y, t):
    # Enumerate integral compositions with x(A) >= t sum_{I subset A} y_I.
    # Equivalence to membership follows from the bipartite flow cut inequalities.
    lower = [sum(t*y for I,y in Y.items() if I & A == I) for A in range(1 << n)]
    total = lower[-1]
    hi = [total - lower[((1<<n)-1) ^ (1<<j)] for j in range(n)]
    def visit(j, used, sums):
        if j == n:
            return int(used == total)
        b = 1 << j
        lo = max(lower[b+i] - v for i,v in enumerate(sums))
        if j == n-1:
            lo = max(lo,total-used)
        return sum(visit(j+1, used+x, sums+[v+x for v in sums])
                   for x in range(lo, min(total-used,hi[j])+1))
    return visit(0,0,[0])


def check(n,G,weighted,brute=True):
    Y = {I: 1 + int(weighted and (I*17+3)%5 < 2) for I in masks(n)
         if I.bit_count() >= 2 and rank(n,subedges(G,I)) == I.bit_count()-1}
    p, cnt = decomposed(n,G,Y)
    d = len(p)-1
    if brute:
        for t in range(d+1):
            predicted = sum(p[i]*t**i*(1+t)**(d-i) for i in range(d+1))
            require(lattice(n,Y,t) == predicted, ("lattice", n, G, Y, t, p))
    return cnt, d+1 if brute else 0


def main():
    # Outside the theorem: the bare standard triangle has coefficient -1/2.
    values = [lattice(3, {7: 1}, t) for t in range(3)]
    # L(t)=a0(1+t)^2+a1*t*(1+t)+a2*t^2. 4*L(1)-L(2)-7*L(0)=2*a1.
    require(values == [1, 3, 6] and F(4*values[1]-values[2]-7*values[0], 2) == -F(1,2),
            ("omitted edges", values))
    require(H(3,1) == [0, F(1,3), -F(1,6), 0], "signed H control")
    require(edge_h(2, [3,3], (), (), 1) == [1,1], "parallel edges")
    require(edge_h(4, [3,6,12], (7,14), (2,2), 3) is None, "Hall violation")
    for b in range(1,12):
        for y in (1,2,3,7):
            Q(b,y)
    cases = slots = counts = 0
    for n in range(1,5):
        all_E = [(1<<i)+(1<<j) for i,j in combinations(range(n),2)]
        for mask in range(1<<len(all_E)):
            G = [e for i,e in enumerate(all_E) if mask >> i & 1]
            for weighted in (False,True):
                points, samples = check(n,G,weighted)
                slots += points
                counts += samples
                cases += 1
    require((cases, counts, slots) == (150, 490, 4394), "small-graph coverage")
    print("Graph and weight cases:", cases, "exact dilation counts:", counts)
    for n in (5,6):
        G = [(1<<i)+(1<<((i+1)%n)) for i in range(n)]
        extra, _ = check(n,G,False,False)
        require(extra == {5: 1710, 6: 50016}[n], ("cycle coverage", n, extra))
        slots += extra
    require(slots == 56120, "total coverage")
    print("Nonnegative inverted entries checked, including cycles C5 and C6:", slots)
    print("PASS")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit("Run without optimization or arguments.")
    main()
