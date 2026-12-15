"""Exact finite checks and polynomial certificates for the path mixing candidate.
Python 3.12+, standard library only. No external data or approximate arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import factorial as fac, comb

def check(x):
    if not x:
        raise ArithmeticError("certificate failed")

def differences(a):
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

def certify(rows):
    # Rows: a polynomial, then individual signed costs; use Newton coefficients.
    cols = [differences(list(a)) for a in zip(*rows,strict=True)]
    for i in range(len(rows)):
        gap = cols[0][i] - sum(abs(col[i]) for col in cols[1:])
        check(gap > 0 if not i else gap >= 0)

def margin(row):
    return row[0] - sum(map(abs,row[1:]))

def mul(A,B,even=False):
    C = Counter()
    for (a,b),x in A.items():
        for (c,d),y in B.items():
            if (a+c+2*(b+d)<=8 if even else max(a+c,b+d)<=4):
                C[a+c,b+d] += x*y
    return C

# Odd: factorial generating functions for independent singletons or Haar triples.
# Mark one z_i and/or conjugate z_j in the same group.
@lru_cache(None)
def group(size,i=-1,j=-1):
    E = Counter()
    terms = [v for v in product(range(5),repeat=size) if sum(v)<=4]
    for a,b in product(terms,repeat=2):
        w = [x-y+(k==i)-(k==j) for k,(x,y) in enumerate(zip(a,b))]
        if (len(set(w))==1 if size==3 else w[0]==0):
            denom = 1
            for u in a+b:
                denom *= fac(u)
            E[sum(a),sum(b)] += F(1,denom)
    return E

def square(a=F(3,5),b=F(7,100)):
    return [1,-2*a,a*a+2*b,-2*a*b,b*b]

def odd_base(n,tri):
    # Returns n^4 times U, A, B, Z (or U, Z with A=B=Z).
    def moment(factors):
        E = {(0,0):1}
        for factor in factors:
            E = mul(E,factor)
        return sum(E.get((i,i),0)*fac(i)**2*c*n**(4-i) for i,c in enumerate(square()))
    S = group(1)
    if tri:
        m = (n-1)//3
        T = group(3)
        U = moment([S]+[T]*m)
        A = moment([S,group(3,0,1)]+[T]*(m-1))
        B = moment([group(1,0),group(3,-1,0)]+[T]*(m-1))
        Z = moment([S,group(3,0),group(3,-1,0)]+[T]*(m-2))
    else:
        U = moment([S]*n)
        Z = A = B = moment([group(1,0),group(1,-1,0)]+[S]*(n-2))
    return U,A,B,Z

def odd_row(n,tri,R8,R10,T10):
    U,A,B,Z = odd_base(n,tri)
    c = square()
    return [-2*n*Z-U,2*(n-1)*(A-Z),2*(n-1)*(B-Z),
            1440*c[3]*R8*n,34560*c[4]*(R10+n*R8),14400*c[4]*T10]

def odd():
    # degree <= 4. Additional samples are consistency checks.
    certify([odd_row(n,False,7,n+6,F(n*n,25)) for n in range(32,40)])
    certify([odd_row(3*m+1,True,16,6*m,0) for m in range(16,24)])
    for m in range(4,16):
        check(margin(odd_row(3*m+1,True,0,0,0))>0)
    for q in [25,49,55]:
        t = (q//5-1)//2 if q%5==0 else 0
        check(margin(odd_row(q//2,False,0,5*(q==55),t*(t-1)))>0)
    print('odd polynomial and small-case bounds: OK')

# Even: bivariate Laurent-coefficient generating functions;
# x marks z+1/z, y marks z^2+1/z^2.
@lru_cache(None)
def exponential(j):
    E = {}
    for a in range(9):
        for b in range(1+(8-a)//2):
            u = sum(comb(a,i)*comb(b,k) for i in range(a+1) for k in range(b+1)
                    if 2*i-a+4*k-2*b==j)
            if u:
                E[a,b] = F(u,fac(a)*fac(b))
    return E

@lru_cache(None)
def exp_multi(n,w):
    if w:
        check(n>0)
        return mul(exponential(w[0]),exp_multi(n-1,w[1:]),True)
    if n==0:
        return {(0,0):1}
    return mul(exponential(0),exp_multi(n-1,()),True)

def even_coeff(n,c):
    N = 2*n
    Q = Counter({(0,0):N*N,(0,1):-F(13,100)*N})
    for d,b in [(2,-F(9,25)*N),(4,F(3,125))]:
        for j in range(d+1):
            Q[j,0] += b*comb(d,j)*c**(d-j)
    P = mul(Q,Q,True)
    @lru_cache(None)
    def B(w):
        if sum(w)>8:
            return 0
        return sum(x*fac(i)*fac(j)*P[i,j] for (i,j),x in exp_multi(n,w).items())
    return B  # N^4 times the actual coefficient

def profile(w):
    return tuple(sorted(abs(i) for i in w if i))

def shifts(n,w):
    # Count profiles of w-d over ||d||_1 <= 2 including d=0.
    L = list(w)+[0,0]
    l = len(w)
    C = Counter({w:1})
    for i in range(l+1):
        for a in [-2,-1,1,2]:
            v = L[:]
            v[i] += a
            C[profile(v)] += 1 if i<l else n-l
    for i,j in combinations(range(l+2),2):
        if i<l and j==l+1:
            continue
        for a,b in product([-1,1],repeat=2):
            v = L[:]
            v[i] += a
            v[j] += b
            C[profile(v)] += 1 if j<l else n-l if i<l else comb(n-l,2)
    check(sum(C.values())==1+2*n*(n+1))
    return {v:k for v,k in C.items() if sum(v)<=8}

def even_row(n,c,counts=None):
    B = even_coeff(n,c)
    U,V,W,Z = map(B,[(),(1,),(2,),(1,1)])
    row = [-(4*n+2*c-1)*Z-U,2*n*(V-c*Z),2*n*(W-Z)]
    if counts is not None:
        for l,num in zip([5,7,8,9,10],counts,strict=True):
            for v,k in sorted(shifts(n,(1,)*l).items()):
                row.append(num*k*B(v))
    return row

def even():
    for c in [0,1]:
        # Degree <= 8 even using the crude degree-4 bound for each B.
        certify([even_row(n,c,[F(2*n,5)+2,F(2*n,7)+2,22,14,
                            2*(F(n,5)+1)**2+2*n+100]) for n in range(34,45)])
        for n in range(2,34):
            check(margin(even_row(n,c))>0)
        for q in (80,98,100,110,112,130):
            n = (q-2*c)//4
            t = n//5 if q%5==0 else 0
            s = n//7 if q%7==0 else 0
            counts = [2*t,2*s+2*(q==110),2*(q==130),0,2*t*t+10*(q==110)]
            check(margin(even_row(n,c,counts))>0)
    print('even polynomial and small-case bounds: OK')

# Center grids: rows repeat on paired indices with sign eps, likewise columns.
# Entry order: all axis representatives then (i,j),(i,-j) for i,j positive.
def center(h,l,eps):
    def rec(u,v,budget):
        if len(v)==l:
            yield u+v+tuple(x+t*y for x in u for y in v for t in (1,eps))
            return
        for y in range(-budget,budget+1):
            cost = abs(y)+sum(abs(x+y)+abs(x+eps*y) for x in u)
            if cost<=budget:
                yield from rec(u,v+(y,),budget-cost)
    for u in product(range(-10,11),repeat=h):
        weight = sum(map(abs,u))
        if weight<=10:
            yield from rec(u,(),10-weight)

def grids():
    cuts = [(r,s,r*(7-s)+s*(5-r)) for r in range(6) for s in range(8)
            if 0<r*(7-s)+s*(5-r)<=10]
    check(cuts==[(0,1,5),(0,2,10),(1,0,7),(1,1,10),
                 (4,6,10),(4,7,7),(5,5,10),(5,6,5)])
    for eps in (1,-1):
        R = list(center(2,3,eps))
        C = Counter(sum(map(abs,v)) for v in R if any(v))
        check(C==({5:8,7:4,8:18,9:12,10:30} if eps==1 else {5:6,7:4,10:42}))
        check(all(max(profile(v),default=0)<=1 for v in R if sum(map(abs,v))<10))
        if eps==1:
            check(Counter((sum(map(abs,v)),sum(v)) for v in R if sum(v) in (0,2) and any(v))
                  =={(10,0):6,(8,2):6,(10,2):1})
            check(Counter(abs(sum(v)) for v in R if sum(map(abs,v))==5)=={5:6,1:2})
    print('full and central grid counts: OK')

def exponents(n):
    for i in range(n):
        for t in [-2,-1,1,2]:
            v = [0]*n
            v[i] = t
            yield tuple(v)
    for i,j in combinations(range(n),2):
        for a,b in product([-1,1],repeat=2):
            v = [0]*n
            v[i],v[j] = a,b
            yield tuple(v)

def check_even_exact(q,c):
    n = (q-2*c)//4
    if q==70:
        R = list(center(2,3,1-2*c))
    else:
        p = 5 if q%5==0 else 7
        R = [tuple(y for x in a for y in [x]*p)+(0,)*(n%p)
             for a in product(range(-2,3),repeat=n//p) if p*sum(map(abs,a))<=10]
    B = even_coeff(n,c)
    def M(d):
        return sum(B(profile(x-y for x,y in zip(r,d))) for r in R)
    U = M((0,)*n)
    Z = B((1,1))
    cost = sum(abs(M(d)-(Z if c or sum(map(abs,d))==2 else 0)) for d in exponents(n))
    check(-(q-1)*Z>U+cost)

def check_odd_exact(p,s):
    q = p*s
    n = q//2
    # For 33 the first coordinate is the singleton on the 3-axis.
    L = F(47,50) if q==33 else F(1)
    C = square(F(27,50),F(57,1000)) if q==33 else square()
    R = [v for v in center(p//2,s//2,1) if sum(v) in (-2,0,2)]
    @lru_cache(None)
    def B(w):
        E = {(0,0):1}
        for i,x in enumerate(w+(0,)*(n-len(w))):
            H = {(j+x,j):(L if not i else 1)**(2*j+x)*F(1,fac(j+x)*fac(j))
                 for j in range(5) if 0<=j+x<=4}
            E = mul(E,H)
        return sum(C[k]*E.get((k,k),0)*fac(k)**2*n**(4-k) for k in range(5))
    def M(d):
        ans = 0
        for r in R:
            if sum(r)!=sum(d):
                continue
            w = [x-y for x,y in zip(r,d)]
            if sum(map(abs,w))<=8:
                ans += B((w[0],)+tuple(sorted(x for x in w[1:] if x)))
        return ans
    U = M((0,)*n)
    values = [(sum(d),M(d)) for d in exponents(n) if sum(map(abs,d))==2]
    Z = sorted(v for t,v in values if not t)[n*n//2]
    cost = sum(abs(v-(0 if t else Z)) for t,v in values)
    check(-2*n*Z>U+cost)

def controls():
    # Independent exact negative control for the parity test, and a positive one.
    # For q=12 and q=16 reduce powers of the primitive 2qth root by
    # Phi_24=x^8-x^4+1 and Phi_32=x^16+1.
    for q,rules in [(12,{4:1,0:-1}),(16,{0:-1})]:
        deg = 8 if q==12 else 16
        def power(j):
            v = [0]*(2*q)
            v[j%(2*q)] = 1
            for k in range(2*q-1,deg-1,-1):
                for m,a in rules.items():
                    v[k-deg+m] += a*v[k]
            return v[:deg]
        D = {}
        collision = False
        for i,j in combinations(range(1,q),2):
            d = tuple(x+y-z-w for x,y,z,w in zip(power(i),power(-i),power(j),power(-j)))
            parity = (i-j)%2
            collision |= D.setdefault(d,parity)!=parity
        check(collision==(q==12))
    # Deliberately oversized coefficient shift must lose the positivity certificate.
    row = even_row(40,1)
    check(margin(row+[2*row[0]])<0)
    print('positive and negative controls: OK')

if __name__=='__main__':
    controls()
    grids()
    odd()
    even()
    for q in (20,28,40,50,56,70):
        for c in (0,1):
            check_even_exact(q,c)
    for p,s in ((3,11),(3,13),(5,7)):
        check_odd_exact(p,s)
    print('exact grouped corrections: OK')
