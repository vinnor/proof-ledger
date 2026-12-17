"""Independent-of-network finite checks for Huang Question 8.3.

These do not run the enormous general grid tests or prove convergence.
"""
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb

a, b = Q(2, 5), Q(59, 120)


def star(t):
    return 2*t-t*t


def bonferroni(n, z, r):
    return sum(comb(n, i)*(-z)**i for i in range(r+1))


def block():
    n = 72_000_000
    p, q = (1-b)**29, b**29 + 29*b**28*(1-b)
    # Taylor remainders at the origin have the sign of the next term,
    # because the derivative of order r+1 has that sign on [0,z].
    assert 0 < p < p+q < 1
    lo = bonferroni(n, p, 5) - bonferroni(n, p+q, 20)
    hi = bonferroni(n, p, 6) - bonferroni(n, p+q, 21)
    assert Q(9, 10000) < lo-star(b) < hi-star(b) < Q(1, 1000)
    # A lone such block does not win.
    assert q < star(b)
    print("block win: gap strictly between 9/10000 and 1/1000")


def sc(F, n):
    for x in F:
        common = (1 << n)-1
        for y in F:
            if x & y == 0:
                common &= y
                if not common:
                    return False
    return True


def upsets(n):
    if not n:
        return [frozenset(), frozenset([0])]
    prev = upsets(n-1)
    bit = 1 << (n-1)
    return [lo | frozenset(x | bit for x in hi)
            for lo in prev for hi in prev if lo <= hi]


def cube():
    n = 5
    fams = upsets(n)
    assert len(fams) == 7581
    tests = (a, Q(9, 20), b)
    weights = {t: [t**x.bit_count()*(1-t)**(n-x.bit_count())
                   for x in range(1 << n)] for t in tests}
    good = equal = 0
    for F in fams:
        if not sc(F, n):
            continue
        good += 1
        for t in tests:
            mass = sum(weights[t][x] for x in F)
            assert mass <= star(t)
            if mass == star(t):
                centers = [x for x in F if x.bit_count() == 1]
                assert len(centers) == 2
                assert F == frozenset(x for x in range(1 << n)
                                      if x & (centers[0] | centers[1]))
                equal += 1
    assert equal == len(tests)*comb(n, 2)
    assert good == 6783
    # Three full stars violate SC even though larger.
    F = [x for x in range(1 << n) if x & 7]
    assert not sc(F, n) and sum(weights[b][x] for x in F) > star(b)
    print("cube: 7581 upsets,", good, "SC,", equal, "two-star equalities")


def slice():
    # Failure at n=2k+1 is real; the conclusion is asymptotic.
    all3 = {sum(1 << i for i in I) for I in combinations(range(7), 3)}
    lines = {sum(1 << i for i in I) for I in combinations(range(7), 3)
             if (I[0]+1) ^ (I[1]+1) ^ (I[2]+1) == 0}
    F = all3 - lines
    # This is the case s=1,k=3 of Huang\x27s Fano construction.
    assert len(lines) == 7 and sc(F, 7) and len(F) > comb(7, 3)-comb(5, 3)
    assert not sc(all3, 7)
    # A non-star at exact target size is a genuine uniqueness exception.
    equal = F - set(sorted(F)[:3])
    assert sc(equal, 7) and len(equal) == comb(7, 3) - comb(5, 3)
    assert all(any(not (x & pair) for x in equal)
               for pair in range(128) if pair.bit_count() == 2)
    assert all(not sc(F | {x}, 7) for x in lines)
    # Exact exhaustive 3-to-2 shadow expansion on 5 points.
    triples = [x for x in range(32) if x.bit_count() == 3]
    for mask in range(1 << len(triples)):
        R = {x for i, x in enumerate(triples) if mask >> i & 1}
        D = {y for y in range(32) if y.bit_count() == 2
             and any((x & y) == y for x in R)}
        assert Q(len(D), 10)**3 >= Q(len(R), 10)**2
    print("Fano: 28 > 25; distinct size-25 exception; seven one-set repairs "
          "rejected; 1024 shadows")


def rounding():
    # No heavy atom and no common point. Added mass > lambda is necessary
    # for the mass-only certificate: equality need not hit every B.
    B = [x for x in range(64) if x.bit_count() == 5]
    lam = Q(1, 6)
    assert all(Q(x.bit_count(), 6) == 1-lam for x in B)
    assert all(any(x & (1 << i) == 0 for x in B) for i in range(6))
    for z in range(64):
        assert (Q(z.bit_count(), 6) > lam) == all(z & x for x in B)
    print("diffuse label control: all 64 addition patterns")


def enclose_power(q, n):
    # Integer outward rounding; invariant: q^n is enclosed by the product
    # of accumulator and remaining (current power)^(remaining exponent).
    D = 10**45
    assert 0 <= q <= 1
    L, H = int(q*D), ceil(q*D)
    A = B = D
    while n:
        if n & 1:
            A, B = A*L//D, (B*H + D-1)//D
        L, H = L*L//D, (H*H + D-1)//D
        n //= 2
    return Q(A,D), Q(B,D)


def outward_block_gap(t):
    meet = 1-(1-t)**29
    meet_light = sum(comb(29,i)*t**i*(1-t)**(29-i) for i in range(1,28))
    U,V = enclose_power(meet,72000000)
    W,Z = enclose_power(meet_light,72000000)
    return U-Z-t*(2-t), V-W-t*(2-t)



def shadows():
    R = [x for x in range(64) if x.bit_count()==4]
    P = [x for x in range(64) if x.bit_count()==2]
    rows = [sum(1<<j for j,z in enumerate(P) if z & x == z) for x in R]
    negative = 0
    for mask in range(1<<len(R)):
        S = 0
        for i,row in enumerate(rows):
            if mask>>i & 1:
                S |= row
        f,g = mask.bit_count(), S.bit_count()
        assert g*g >= 15*f
        negative += (g**4 < 15**3*f)  # excessive strengthening to exponent 1/4
    assert negative > 0
    print("6-point 4-to-2 shadows:",1<<len(R),"reject stronger exponent:",negative)


def filter_control():
    # Arbitrary proposed good families, even nonmonotone. Filter by existence
    # of a contained good pattern and a point meeting all disjoint good sets.
    sub = [sum(1<<y for y in range(16) if y & z == y) for z in range(16)]
    hit = [sum(1<<y for y in range(16) if y & z) for z in range(16)]
    fail = 0
    for mask in range(1<<16):
        raw = [z for z in range(16) if sub[z] & mask]
        F = [z for z in raw if any(not mask & ~hit[z|(1<<i)] for i in range(4))]
        assert sc(F,4)
        assert all(z|(1<<i) in F for z in F for i in range(4))
        fail += not sc(raw,4)
    assert fail == 50176
    print("4-point proposed pattern families:",1<<16,"unsafe before filtering:",fail)


def constants_grid():
    g = 1-2*b
    c = g/4
    assert c==Q(1,240) and 1/(2*(1-b)) < 1-c
    u = c**240/2
    T = Q(1,(1000*16**200)**2)
    eta = T*u/10000
    assert 4*eta+24*100*eta/T < u
    checks = reject = 0
    for j in range(1,7):
        m = 2**(j+2)
        step = (b-a)/m
        assert 2*step/a**2 == Q(55,192*2**j)
        eps = eta*step/8
        h = eps/16
        lam = eps*h/32
        delta = g*lam/4
        assert 0<h<step/2 and delta/(g*(1-delta))<lam
        assert h*(1-lam)-lam >= h/2 and 4*lam/h<=eps/8
        assert eps/4+2*h < eps
        # P in quarter-step units. Enumerate all monotone test tables
        # compatible with success only above P and mandatory transfer.
        for r in range(1,4*m):
            p = a+step*r/4
            for first in range(1,m+2):  # m+1 means none
                if first<=m and 4*first<=r:
                    continue
                if first>1 and 4*(first-2)>r:
                    continue
                z = a+step*min(first,m)
                assert 0<=z-p<=2*step and 0<=1/p-1/z<=2*step/a**2
                reject += z-p > step
                checks += 1
    assert (checks, reject) == (4020, 1986)
    print("admissible grid tables:",checks,"reject one-step error:",reject)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit("Run without -O or extra arguments")
    block()
    lo, hi = outward_block_gap(b)
    assert Q(92164373039, 10**14) < lo <= hi < Q(92164373040, 10**14)
    assert outward_block_gap(b-Q(1, 1000))[1] < 0
    print("Outward block gap in (0.00092164373039, 0.00092164373040); "
          "the same construction loses at b - 1/1000")
    cube()
    slice()
    rounding()
    shadows()
    filter_control()
    constants_grid()
    print("PASS: Huang 8.3 exact finite controls")
