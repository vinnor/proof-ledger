"""Exact checks of two-sided cloning. Python 3.12+, stdlib only."""
from fractions import Fraction as F
from itertools import product


def solve(a, l):
    # x_internal = (l I - A)^(-1) 1 by rational elimination.
    m = [[F(l * (i == j) - v) for j, v in enumerate(row)] + [F(1)]
         for i, row in enumerate(a)]
    for i in range(len(m)):
        m[i] = [v / m[i][i] for v in m[i]]
        for j in range(len(m)):
            if i != j:
                m[j] = [v - m[j][i] * w for v, w in zip(m[j], m[i])]
    return [row[-1] for row in m]


def check(c, d, extra, l):
    # One extra external vertex; set its coordinate to 1/gamma
    # where gamma^2 = l / sum(x). No irrational arithmetic is needed.
    bits = [c, c] + [1 - c] * d + [c] + extra
    a = [[bits[max(i, j)] if i != j else 0 for j in range(len(bits))]
         for i in range(len(bits))]
    x = solve(a, l)
    assert min(x) > 0
    ext = sum(x) / l  # square of external coordinate
    z = sum(v*v for v in x) + ext
    assert all(l*x[i] == 1 + sum(v*w for v,w in zip(row, x))
               for i,row in enumerate(a))
    D = range(2, 2+d)
    i, j = (2+d, 1) if c else (1, 2+d)
    s, L = l+c, l-(1-c)*(d-1)
    T, B, p = x[i]+x[j], x[i]-x[j], sum(x[v] for v in D)
    assert s*B == p and p > 0
    A, r, alpha = T*B, p*p/(d*z), F(1, 3)
    h = alpha*T/s
    P, Q = 1+d*h*h/z, (A+2*p*h)/z
    E, O = (c*B*B+d*T*h-d*L*h*h)/z, (s*A+d*B*h)/z
    ratios = []
    for t in (-1, 1):
        aa = [row.copy() for row in a]
        xx = x.copy()
        xx[i] = xx[j] = x[i] if t == 1 else x[j]
        for v in D:
            aa[i][v] = aa[v][i] = aa[j][v] = aa[v][j] = int(t == 1)
        assert all(1 + sum(v*w for v,w in zip(aa[k], xx)) - l*xx[k]
                   == t*x[i] for k in D)
        for v in D:
            xx[v] += t*h
        norm = sum(v*v for v in xx) + ext
        qf = sum(u*sum(v*w for v,w in zip(row, xx))
                 for u,row in zip(xx,aa)) + 2*sum(xx) - l*norm
        assert norm/z == P+t*Q > 0
        assert qf/z == E+t*O+(1-t)*d*B*h/z
        # Negative control: omitting the correction breaks the minus identity.
        assert (qf/z == E+t*O) == (t == 1)
        if (c,d,extra,l,t) == (0,1,[],3,-1):
            assert ext == F(46,63) and z == F(884,441)
            assert qf/z == F(-1672,5967) and E-O == F(-3629,11934)
            assert qf/z - (E-O) == F(95,3978)
        ratios.append(qf/norm)
    assert sum(ratios)/2 > (E*P-O*Q)/(P*P-Q*Q)
    g = (E*P-O*Q)*s*z/(d*T*T)
    rhs = (c*r*z/(s*T*T)-r + alpha*(1-B*B/z-2*r)
           + alpha**2*((F(c,s)-2)*B*B/z-F(L,s))
           + d*alpha**3*T*T/(s*s*z)*(1-alpha*F(L,s)))
    assert g == rhs > (2-20*r)/9
    if r <= F(1,10):
        assert sum(ratios) > 0
    return r <= F(1,10)


if __name__ == "__main__":
    flags = [check(c,d,extra,d+len(extra)+inc)
             for c,d,extra,inc in product([0,1],range(1,9),
                                         [[],[0],[1],[0,1,0,1]], [4,11])]
    check(0,1,[],3)  # reviewer's counterexample to the old equality
    assert any(flags) and not all(flags)
    print(f"{len(flags)} rational instances, both signs; {sum(flags)} small-mass cases")
