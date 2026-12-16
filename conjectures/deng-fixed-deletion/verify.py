"""Exact finite controls for the fixed-deletion argument. Python 3, stdlib."""
from itertools import product
from math import isqrt
from functools import lru_cache


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def root_interval(a, b, n):
    # dyadic bracketing for (a/b)^(1/n), in units of 1/L
    L = 1 << 100
    check(0 < a <= b and n >= 1, "root interval inputs")
    l, h = 0, L
    while h-l > 1:
        v = (l+h)//2
        if v**n * b <= a*L**n:
            l = v
        else:
            h = v
    check(l**n*b <= a*L**n <= h**n*b, "dyadic root")
    return l, h, L


def run(d, weights):
    N = 1 << d
    full = (1 << N) - 1
    tiles = [[] for _ in range(N)]
    for state in product((-1, 0, 1), repeat=d):
        face = [v for v in range(N) if all(a < 0 or (v >> j) & 1 == a
                                           for j, a in enumerate(state))]
        for v in face:
            tiles[v].append((sum(1 << z for z in face), weights[state.count(-1)]))

    @lru_cache(None)
    def partitions(U):
        if not U:
            return 1
        v = (U & -U).bit_length()-1
        return sum(w*partitions(U ^ F) for F, w in tiles[v] if U & F == F and w)

    Z = [partitions(full ^ A) for A in range(full+1)]
    z, p, edge, square = Z[0], Z[1], Z[3], Z[15]
    check(p*p <= edge*z, "one vertex")
    # Cauchy--Schwarz lower bound, clearing the one radical
    r = (d*edge)**2-p*d*edge
    check(r <= 0 or r*r <= (p*d*(d-1))**2*edge*square, "star")
    corner = Z[7]
    check(corner*corner <= edge*square, "three holes")
    check((d*edge)**2 <= p*(d*edge+d*(d-1)*corner), "star moment")

    # For every cut, check the centered Gram inequality; a deliberately
    # impossible perturbation of the mixed product must fail it.
    gram_count = 0
    for i in range(d):
        half0 = sum(1 << v for v in range(N) if not (v >> i) & 1)
        for A in range(full+1):
            a, b = A & half0, A & (full ^ half0)
            aa, bb = a | (a << (1 << i)), b | (b >> (1 << i))
            def valid(mixed):
                lhs = (z*mixed - Z[a]*Z[b])**2
                return lhs <= (z*Z[aa]-Z[a]**2)*(z*Z[bb]-Z[b]**2)
            check(valid(Z[A]), "Gram inequality")
            if not b:
                check(not valid(Z[A]+1), "mutated Gram product accepted")
            gram_count += 1

    # All patterns, and every distinguishing coordinate projection.
    cases = positive = 0
    for K in range(1, N):
        n = 1 << K.bit_count()
        q = Z[(1 << n)-1]
        l, h, L = root_interval(q, z, n)
        for A in range(full+1):
            m = A.bit_count()
            if m > n:
                continue
            if len({v & K for v in range(N) if A >> v & 1}) != m:
                continue
            check(Z[A]**n <= q**m * z**(n-m), "chessboard")
            if m < 2:
                check(Z[A] == (z if m == 0 else p), "base")
            else:
                # z*(1-m^2)*u^m + m^2*p*u^(m-1) bounded above.
                upper = (1-m*m)*z*l**m + m*m*p*h**(m-1)*L
                check(Z[A]*L**m >= upper, "deficit")
                lower = (1-m*m)*z*h**m + m*m*p*l**(m-1)*L
                if lower > 0:
                    positive += 1
                    check(0 < upper, "zero-moment mutation accepted")
            cases += 1
    return gram_count, cases, positive


def subs(a):
    mask = a
    yield a
    while a:
        a = (a-1) & mask
        yield a


def pack(d, w, T, cross=False):
    # w has numerators in quarters. T is a common scale (not per tile).
    # Multiply square-free factors (1 + weight*monomial(face)) with x_v^2=0.
    # Within a half, unused vertices become singletons. Across the cut even
    # one-point projections must be included among the possible faces.
    N = 1 << d
    dp = {0:T}
    for free in range(int(not cross), N):
        a = w[free.bit_count()+int(cross)]
        for fixed in subs((N-1)^free):
            tile = sum(1 << (fixed | x) for x in subs(free))
            for support, val in list(dp.items()):
                if support & tile or not a:
                    continue
                scale, rem = divmod(val*a, 4)
                check(not rem, "packing scale")
                union = support | tile
                dp[union] = dp.get(union, 0)+scale
    z = [dp.get(h, 0) for h in range(1 << N)]
    if cross:
        return z
    # Subset-zeta transform: include all packings within each allowed set.
    for j in range(N):
        step = 1 << j
        for b in range(0, len(z), 2*step):
            for i in range(b, b+step):
                z[i+step] += z[i]
    return z[::-1]   # index by deletions


def run_crossing(w):
    d = len(w)-1
    N, h = 1 << d, 1 << (d-1)
    T = 4**(N//8)   # each fractional-weight block consumes >=8 full vertices
    Z = pack(d,w,T)
    L = pack(d-1,w,T)
    X = pack(d-1,w,T,True)
    z, p, q, s = Z[0], Z[1], Z[3], Z[15]
    check(z*q >= p*p and Z[7]**2 <= s*q, "singleton or corner")
    check((d*q)**2 <= p*(d*q+d*(d-1)*Z[7]), "star moment")
    check(s*z > q*q, "negative control: dropping injectivity went undetected")
    # Rebuild the entire Gram matrix from crossing-family support weights,
    # independently of Z. The deliberately altered empty term cannot fit.
    F = (1 << h)-1
    G = [[0]*(F+1) for _ in range(F+1)]
    for U, a in enumerate(X):
        if a:
            row = [(j,L[j|U]) for j in subs(F^U)]
            for j, val in row:
                for k, val2 in row:
                    G[j][k] += a*val*val2
    check(G[0][0]-X[0]*L[0]**2 != z*T*T, "omitted crossing-free term")
    cuts = cases = split = positive = 0
    for i in range(d):
        bit = 1 << i
        embed = [sum(1 << ((v % bit)+2*bit*(v//bit))
                     for v in range(h) if a >> v & 1) for a in range(F+1)]
        for j, a in enumerate(embed):
            for k, b0 in enumerate(embed):
                b = b0 << bit
                A = a|b
                check(G[j][k] == T*T*Z[A], "weighted Gram reconstruction")
                cuts += 1
    # Iterate injective patterns directly by selecting <=1 point per fiber.
    scale = 1 << 80
    for K in range(1,N):
        k = K.bit_count()
        n = 1 << k
        face = sum(1 << x for x in subs(K))
        Q = Z[face]
        check(Q == Z[(1 << n)-1], "face orientation")
        # Exact lower endpoint t/scale for the normalizer, via repeated isqrt.
        t = Q*(scale**n)//z
        for _ in range(k):
            t = isqrt(t)
        check(z*t**n <= Q*scale**n < z*(t+1)**n and z*t >= p*scale,
              "normalizer bracket")
        patterns = [0]
        for v in subs(K):
            choices = [0]+[1 << (v|x) for x in subs((N-1)^K)]
            patterns = [a|b for a in patterns for b in choices]
        admissible = set(patterns)
        check(len(admissible)==(1+(N//n))**n, "injectivity count")
        for A in patterns:
            m = A.bit_count()
            check(Z[A]**n <= Q**m*z**(n-m), "projection upper")
            cases += 1
            if m < 2:
                check(Z[A] == (z if not m else p), "base")
                continue
            # f(x)=(1-m^2) z x^m + m^2 p x^(m-1) decreases on x>=p/z.
            bound = t**(m-1)*(m*m*p*scale-(m*m-1)*z*t)
            check(Z[A]*scale**m >= bound, "deficit lower")
            if m*m*p*scale > (m*m-1)*z*(t+1):
                positive += 1
        for i in range(d):
            stride = 1 << i
            if not K & stride:
                continue
            H = sum(1 << v for v in range(N) if v & stride)
            for A in patterns:
                b = A & H
                a = A ^ b
                if not (a and b):
                    continue
                aa, bb = a | (a << stride), b | (b >> stride)
                check(aa in admissible and bb in admissible, "duplicate projection")
                # Center against the empty vector. Orthogonal residuals
                # satisfy CS before the normalization by u.
                check((z*Z[A]-Z[a]*Z[b])**2 <=
                      (z*Z[aa]-Z[a]**2)*(z*Z[bb]-Z[b]**2), "centered Gram")
                split += 1
    return cuts, cases, split, positive


def main():
    totals = [0, 0, 0]
    for d in (2, 3, 4):
        for w in sorted({t[:d+1] for t in ((1,1,1,0,0), (1,1,1,1,1), (1,1,1,2,3))}):
            result = run(d, w)
            totals = [a+b for a,b in zip(totals, result)]
            print(d, w, result)
    check(totals[2] > 0, "no nontrivial deficit controls")
    print("PASS: centered Gram, distinguishing patterns, positive lower bounds:", totals)

    totals = [0]*4
    for extra in [(),(3,),(0,11),(7,0),(1,13),(27,2)]:
        w = (4,4,4)+extra
        result = run_crossing(w)
        totals = [a+b for a,b in zip(totals,result)]
        print(w,"/4:",result)
    check(totals[-1]>0, "vacuous tests")
    print("PASS: cuts, projections, splits, strictly positive deficit bounds:", totals)

if __name__ == "__main__":
    main()
