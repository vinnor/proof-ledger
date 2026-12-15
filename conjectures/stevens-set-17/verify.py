"""Exact finite checks for SET on seventeen cards (Python 3.12+, stdlib).
The universal upper bound is proved analytically in paper.tex.
"""
from itertools import combinations, product
from math import comb as C


def check(condition):
    if not condition:
        raise AssertionError("failed check")


def space(d):
    return set(product(range(3), repeat=d))


def lines(points):
    # Direct game rule, independent of modular arithmetic in the proof.
    return [t for t in combinations(sorted(points), 3)
            if all(len(set(coord)) != 2 for coord in zip(*t))]


def classes(V):
    # Construct all hyperplanes, deduplicating parallel classes by their sets.
    return {frozenset(frozenset(p for p in V
                                if sum(x*y for x, y in zip(p, f)) % 3 == h)
                      for h in range(3))
            for f in V if any(f)}


def check_3space():
    V = space(3)
    all_lines = lines(V)
    check(len(all_lines) == 117 and all(sum(p in t for t in all_lines) == 13
                                      for p in V))
    groups = classes(V)
    check(len(groups) == 13)
    planes = [P for g in groups for P in g]
    check(len(set(planes)) == len(planes) == 39)
    check(all(len(g) == 3 and set().union(*g) == V for g in groups))
    check(all(len(P) == 9 for P in planes))
    check(all(sum(p in P and q in P for P in planes) == 4
              for p, q in combinations(V, 2)))
    # True minima on one complete affine plane, by direct line counts.
    P = sorted(space(2))
    check([min(len(lines(B)) for B in combinations(P, n))
           for n in (4, 5, 6)] == [0, 1, 2])
    # If at most one line in T, five-point planes have the same line.
    # Each pair of such planes intersects in exactly that line.
    for t in all_lines:
        containing = [P for P in planes if set(t) <= P]
        check(len(containing) == 4)
        check(all(A & B == set(t) for A, B in combinations(containing, 2)))
    triples = [a for a in product(range(6), repeat=3)
               if sum(a) == 10 and a.count(5) <= 1]
    bounds = [max(sum(C(x, 2) for x in a) for a in triples if a.count(5) == k)
              for k in (0, 1)]
    check(bounds == [13, 16])
    total = max((13-k)*bounds[0] + k*bounds[1] for k in range((10-3)//2 + 1))
    check(total == 178 < 4*C(10, 2) == 180)


def check_4space():
    V = space(4)
    B = {(x, y, z, w) for x, y, z, w in V
         if w == 0 and (z == 0 or y == 0 or (x, y) == (0, 1))}
    H = {p for p in V if p[-1] == 0}
    check(len(B) == 17 and len(lines(B)) == 30)
    check(len(H-B) == 10 and len(lines(H-B)) == 2)
    # Moving a point out of the hyperplane destroys precisely four lines.
    D = (B - {(0, 1, 1, 0)}) | {(0, 1, 1, 1)}
    check(len(D) == 17 and len(lines(D)) == 26)
    groups = classes(V)
    planes = [P for g in groups for P in g]
    check(len(groups) == 40 and len(set(planes)) == len(planes) == 120)
    check(all(len(g) == 3 and set().union(*g) == V for g in groups))
    check(all(len(P) == 27 for P in planes))
    for S in (B, D, set(sorted(V)[::5][:17])):
        check(len(S) == 17)
        L = len(lines(S))
        sizes = [len(P & S) for P in planes]
        check([sum(C(x, k) for x in sizes) for k in range(4)]
              == [120, 680, 1768, 2720+9*L])
        check(sum((9-x)*(x-5)**2 for x in sizes) == 54*(24-L))


def arithmetic():
    for x in range(28):
        value = (9-x)*(x-5)**2
        check(value == 225-97*x+32*C(x, 2)-6*C(x, 3))
        if x <= 9:
            check(value >= 0)
    for L in range(C(17, 2)//3 + 1):
        check(225*120-97*40*17+32*13*C(17, 2)-6*(4*C(17, 3)+9*L)
              == 54*(24-L))
    for a in range(10, 14):
        s = 17-a
        upper = a*(a-1)+s*(s-1)+s*s
        check(upper == [181, 176, 177, 184][a-10] < 6*31)
        for b in range(s+1):
            c = s-b
            check(2*sum(C(n, 2) for n in (a, b, c)) + 6*b*c <= upper)
    for a in range(14, 18):
        t = 27-a
        raw = 117-13*t+C(t, 2)+C(17-a, 2)
        check(raw == [29, 28, 29, 32][a-14])
        check(raw - (2 if t == 10 else 0) <= 30)


if __name__ == "__main__":
    check_3space()
    check_4space()
    arithmetic()
    print("PASS: 30 lines; perturbation 26; complement 2; moments and bounds checked.")
