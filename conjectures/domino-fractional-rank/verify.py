"""Exact finite arithmetic for the written Domino rate proof.

Python 3.12 standard library. Run with assertions enabled. The analytic
argument, including the passage to exact partitions, is in paper.tex.
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
D = 10**37

class I:
    """Outward rounded rational intervals."""
    def __init__(self, a, b=None):
        a, b = Q(a), Q(a if b is None else b)
        assert a <= b
        self.a = Q((a*D)//1, D)
        self.b = Q(-((-b*D)//1), D)

    def __add__(self, o):
        o = ii(o)
        return I(self.a+o.a, self.b+o.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, o):
        return self + (-ii(o))

    def __rsub__(self, o):
        return ii(o) + (-self)

    def __mul__(self, o):
        o = ii(o)
        p = [x*y for x in (self.a,self.b) for y in (o.a,o.b)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = ii(o)
        assert o.a > 0
        return self * I(1/o.b, 1/o.a)

    def __rtruediv__(self, o):
        return ii(o) / self

    def __pow__(self, n):
        assert n == 2
        return self*self

    def within(self, lo, hi):
        assert Q(lo) < self.a <= self.b < Q(hi), (lo, self.a, self.b, hi)

def ii(x):
    return x if isinstance(x,I) else I(x)

def sqrt(x):
    x = ii(x)
    return I(Q(isqrt((x.a*D**2)//1), D), Q(1+isqrt((x.b*D**2)//1), D))

def log(x):
    # 2 atanh((x-1)/(x+1)), with a symmetric geometric tail
    z = (x-1)/(x+1)
    z.within('-.6','.6')
    p, s = z, I(0)
    for i in range(80):
        s += p/(2*i+1)
        p *= z*z
    return 2*s + I(-1,1)*(2*Q(3,5)**161/(1-Q(3,5)**2))

def h(z):
    return log((1+z)/(2*z))

def params(x,y):
    r = sqrt(2*x*y)
    s = (sqrt(1+2*r*(1+r))-1)/(1+r)
    C = log(s*(1+x)*(1+y)/(2*r*r))
    return r,s,C

def contacts():
    bounds = [
        ('.1896846305437112946583','.4394681314446091447047437'),
        ('.1896846305437112946584','.4394681314446091447045935')]
    dy = Q(1,10**25)
    x = I(bounds[0][0],bounds[1][0])
    y = I(bounds[1][1],Q(bounds[0][1])+dy)
    (h(x)-1/(1+x)).within(0,1)
    (h(y)-1/(1+y)).within(-1,0)
    for sg,(z,w) in zip([1,-1],bounds):
        z = I(z)
        w = I(w,Q(w)+dy)
        assert (I(w.a)*h(I(w.a))-z*h(z)).a > 0
        assert (I(w.b)*h(I(w.b))-z*h(z)).b < 0
        r,s,C = params(z,w)
        assert (sg*(C-h(z)*r/(2*w))).a > 0
    return x,y

def small(c):
    x,y = contacts()
    r,s,C = params(x,y)
    a = 1/(2+4*r)
    b = r*a
    Z = 2+4*s+s*s
    u,v = x/r,y/r
    g = 1-(u+v)/2
    p = (a+b*(u+v))/2
    sig = 2*b*g
    b0,b1 = b*v/(2*p),b*u/(2*p)
    l = sqrt((1-b1)/(1-b0))
    eps = (s*s/Z-4*p*b0*b1)/(p*(b0-b1)**2)
    rho = 1/(Z*(a+b*u)*(a+b*v))
    rho.within("2.244641014820507224","2.244641014820507225")
    Xs = s/(2*Z*b*b*rho)
    Xu = u*s/(Z*b*(a+b*u)*rho)
    Xv = v*s/(Z*b*(a+b*v)*rho)
    A,B = C-h(x),C-h(y)
    L = -(A+B)/2
    A.within('-.62','-.61')
    B.within('.03','.04')
    C.within('.53','.54')
    L.within('.28','.29')
    u.within('.46','.47')
    v.within('1.07','1.08')
    eps.within('.71','.72')
    (eps-c/9).within(0,1)
    U,V = u*u/Xu,v*v/Xv
    K = (l+1/l)**2/4
    S = (l+1/l)*(U*l+V/l)/4
    W = (l*U+V/l)**2/4
    a0 = c*(K-1)/(2*rho)
    (p-a0/9).within('.2','.23')
    b2 = (u*(C-A)**2/2+v*(C-B)**2/2-C*C)/8
    b2.within('.018','.020')
    (g-b2/9).within('.2','.25')
    F = (U+V)/2+eps*(S-(U+V)/2)
    J = c*((U+V)/2-S)
    P1 = Xs*(2*a0*F+J*sig)+2*(-a0*g*g-2*p*g*b2)-2*rho*Xs*(2*a0*p-a0*sig)
    P2 = Xs*2*a0*J+2*(p*b2*b2+2*a0*g*b2)+4*rho*Xs*a0*a0
    assert P1.b < 0 and (P1+P2/9).b < 0
    # e^L=1/sqrt(Xu Xv)
    gain = (c*(W-U*V)-a0*rho)/p
    loss = L**2/(2*sig*sqrt(Xu*Xv)*(1-L*L/36)**2)
    assert gain.a > loss.b
    return True

# t=i/60. Each row gives i_right and (y,z,a,b,w) in millionths.
TABLE = [
(21,555828,1000000,0,0,244427),
(22,558164,1000000,0,0,244032),
(23,560451,1000000,0,0,243647),
(24,562690,1000000,0,0,243271),
(26,564925,1000000,0,0,244076),
(28,569171,1000000,0,0,243331),
(30,573235,1000000,0,0,242632),
(32,577120,1000000,0,0,241979),
(35,580894,1000000,0,0,242368),
(39,586227,1000000,0,0,242427),
(43,592714,1000001,0,0,241367),
(48,598704,1000000,0,0,241299),
(54,605450,1000000,0,0,241129),
(60,612490,1000000,0,0,240318),
(69,618887,1000000,0,0,241650),
(78,626635,1000000,0,0,241254),
(90,633239,1000000,0,0,242799),
(102,654933,987961,38035,89221,240633),
(120,712857,948412,82032,182079,231939),
(150,770635,914392,111849,233268,221158),
(180,857586,857586,140032,268138,203618),
(240,871560,871560,161552,288233,191115),
(300,891465,891466,193694,308994,165873),
(360,905893,905893,217465,321311,146509),
]

def upperpower(base, exponent):
    # Return rational upper bound on base**exponent using integer comparison.
    m,n = exponent.numerator,exponent.denominator
    assert base >= 0 and m >= 0
    d = 10**10
    threshold = (base**m)*d**n
    lo,hi = 0,10*d
    assert hi**n >= threshold
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**n < threshold:
            lo = mid
        else:
            hi = mid
    return Q(hi,d)

def middle(row,i):
    y,z,a,b,w = [Q(v,10**6) for v in row[1:]]
    X,Y,Z = 1+a*a,y*y+b*b,z*z+b*b
    re = (y*z-b*b-a*b*(y+z))/X
    u,v = (2-y-z)/w,(1-2*re)/w
    E = (2+w)/Q('2.2446')
    # E^t |G|^(1+t) = (E^2 |G|^2)^((1+t)/2) / E
    H = [upperpower(E*E*j,Q(60+i,120))/E for j in (X,Y,Z,Y*Z/X,u*u,v*v)]
    return max(H[0],(H[1]+H[2]+w*H[4])/2,2*H[3]+w*H[5]) < 1

def run():
    assert small(Q(31,10))
    # Negative: no erasure adjustment cannot pay for the signed center.
    try:
        small(Q(0))
    except AssertionError:
        pass
    else:
        raise AssertionError("missing negative control")
    i = 20
    for row in TABLE:
        j = row[0]
        assert j > i and middle(row,i) and middle(row,j)
        i = j
    assert i == 360
    assert not middle((21,500000,1000000,0,0,250000),20)
    a,b = Q(89,191),Q(60,191)
    assert 2*(1-b*b-2*a*b) == 1+a*a
    L2, beta, d = 1+a*a,(1+b*b)/(1+a*a),1/Q('2.2446')
    assert 2*beta**7 < 1 and 4*d*d*L2 < 1 and (4*d*d*L2)**7 < (2*d)**2
    print("PASS: contacts, small t, 24 intermediate intervals, tail, negative controls")
    print("2.244641014820507224 < rho < 2.244641014820507225")
if __name__ == "__main__":
    run()
