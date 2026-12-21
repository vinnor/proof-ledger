#!/usr/bin/env python3
"""Finite type-D checks for mixed-alphabet Schubert coefficients. CPython >=3.8; no third-party packages.
Finite checks only: they do not certify the general algebraic geometry proof.
"""
from itertools import combinations, product, permutations
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import factorial

def wd(n):
    return [tuple(a*b for a,b in zip(p,s)) for p in permutations(range(1,n+1))
            for s in product((1,-1),repeat=n) if s.count(-1)%2 == 0]
def act(w,i):
    return w[abs(i)-1]*(1 if i>0 else -1)
def comp(w,b):
    return tuple(act(w,i) for i in b)
def simple(w,k):
    x=list(w)
    if k==0: x[0],x[1]=-x[1],-x[0]
    else: x[k-1],x[k]=x[k],x[k-1]
    return tuple(x)
def rt(k):
    return (1,2) if k==0 else (-k,k+1)
def negroot(a,b):
    return (a if abs(a)>abs(b) else b)<0
def idw(m):
    return tuple(range(1,m+1))
@lru_cache(None)
def word(w):
    p=w; rev=[]
    while p!=idw(len(p)):
        for k in range(len(p)):
            a,b=rt(k)
            if negroot(act(p,a),act(p,b)): break
        else: raise AssertionError(p)
        rev.append(k); p=simple(p,k)
    return tuple(reversed(rev))
def norm(a,b):
    return tuple(sorted((a,b),key=abs))
def maproot(r,f):
    return norm(*(f(a) for a in r))
def roots(m):
    return {r for i,j in combinations(range(1,m+1),2) for r in ((-i,j),(i,j))}
def head(x):
    n=len(x);return x+tuple(range(n+1,2*n+1))
def swap(n):
    return tuple(range(n+1,2*n+1))+tuple(range(1,n+1))
def tangent(n):
    W=wd(n); tau=swap(n); pos=roots(2*n)
    translated={maproot(r,lambda a:act(tau,a)) for r in pos}
    within={norm(-j,i) for i in range(1,n+1) for j in range(1,n+1) if i!=j}
    pairs=set(combinations(range(1,n+1),2))
    cross={norm(i,-j) for i in range(1,n+1) for j in range(n+1,2*n+1)}
    total=set(); nolevi=set()
    for b in W:
        A=head(b)
        tan={maproot(r,lambda a:-act(A,a)) for r in pos}
        missing=tan & (translated-within)
        assert missing<=pairs|cross, (b,missing-pairs-cross)
        total |= missing
        nolevi |= (tan&translated)-pairs-cross
    # Negative controls: each type of H direction really is required,
    # and with the Levi removed some unallowed y-difference is missing.
    assert total==pairs|cross
    assert nolevi and nolevi<=within
    # Exponent-vector check: sums of two line weights are not roots.
    def vec(r):
        x=[0]*(2*n)
        for i in r: x[abs(i)-1]+=1 if i>0 else -1
        return tuple(x)
    allroots={vec(r) for r in pos}|{tuple(-a for a in vec(r)) for r in pos}
    vs=[vec(r) for r in pairs|cross]
    assert all(tuple(a+b for a,b in zip(x,y)) not in allroots for x in vs for y in vs)
    print("D%d tangent fixed points=%d allowed/necessary weights=%d"%(n,len(W),len(total)))

def res(w,par,n):
    """Billey restrictions for all v in head D_n, at w possibly in D_{2n}.
    Compute subword sums by DP. No moving group or intersection used.
    """
    p=idw(len(w)); d={idw(n):1}
    for k in word(w):
        a,b=rt(k); wt=act(par,act(p,a))+act(par,act(p,b))
        if k<n:
            d2=defaultdict(int,d)
            for x,coef in d.items():
                i,j=rt(k)
                if not negroot(act(x,i),act(x,j)):
                    d2[simple(x,k)]+=coef*wt
            d=dict(d2)
        p=simple(p,k)
    assert p==w
    return d

def coeffs(y,z):
    n=len(y); W=sorted(wd(n),key=lambda w:len(word(w))); t=swap(n)
    N=len(W); A=[res(b,y,n) for b in W]
    # tau applied to a polynomial in t replaces the coordinate tuple (y,z) by (z,y).
    M=[res(comp(t,head(b)),tuple(z)+tuple(y),n) for b in W]
    D={}; e=idw(n)
    for i,u in enumerate(W):
        for v in W:
            c={}
            for k,w in enumerate(W):
                f=A[k].get(u,0)*M[k].get(v,0)
                f-=sum(c.get(x,0)*a for x,a in A[k].items())
                val=Fraction(f,A[k][w]); assert val.denominator==1
                if val:
                    assert len(word(w))<=len(word(u))+len(word(v))
                    c[w]=int(val)
            D[u,v]=c
            if v==e: assert c=={u:1}
    fork=simple(e,0); ordinaryfork=simple(e,1)
    assert D[fork,fork][fork]==y[0]+y[1]
    assert D[e,ordinaryfork].get(e,0)==y[0]-z[0]
    if y==z:
        for u in W:
            assert D[e,u]=={u:1}
            for v in W: assert D[u,v]==D[v,u]
    return D

if __name__=="__main__":
    for n in (2,3,4,5): tangent(n)
    n=3; N=factorial(n)*2**(n-1)
    cases=[((-1,3,8),(-4,-9,-2)),((6,2,9),(-1,1,-3)),((2,-1,4),(-1,-1,-1))]
    for y,z in cases:
        assert all(y[i]+y[j]>=0 for i,j in combinations(range(n),2))
        assert all(a-b>=0 for a in y for b in z)
        d=coeffs(y,z)
        assert all(a>=0 for c in d.values() for a in c.values())
        print("D3 exact mixed products; triples=%d, y=%s z=%s"%(N**3,y,z))
    y=(-2,3,8); coeffs(y,y)
    # Outside the certified cone: the identity mixed simple divisor must be negative.
    d=coeffs((2,3,7),(5,11,13)); e=idw(3)
    assert d[e,simple(e,1)][e]==-3
    print("Matched same-alphabet symmetry and identity, both fork controls, and outside-cone negative.")
