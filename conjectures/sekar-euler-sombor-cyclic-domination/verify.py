#!/usr/bin/env python3
"""Exact small-order comparison of the record formula and an unrelated all-edge-sets oracle.
No files, packages, network, randomization, floating-point arithmetic or precomputed graph lists.
Run python3 verify.py. An optional numeric argument sets the largest order (default 5)."""
from itertools import combinations, product
from functools import cache
from math import isqrt
import sys

# Algebraic weights: coefficient vector of sqrt(squarefree positive integer).
# Equality of vectors is enough to prove equality; dyadic bounds distinguish unequal values.
@cache
def term(a,b):
    z=a*a+a*b+b*b
    k=1
    for j in range(2,isqrt(z)+1):
        if z%(j*j)==0: k=j
    return ((z//(k*k),k),)
@cache
def plus(a,b):
    d=dict(a)
    for k,v in b: d[k]=d.get(k,0)+v
    return tuple(sorted((k,v) for k,v in d.items() if v))
@cache
def order(a,b):
    d=plus(a,tuple((k,-v) for k,v in b))
    if not d: return 0
    for p in (8,16,32,64,128,256):
        lo=hi=0
        for k,v in d:
            t=isqrt(k<<(2*p))
            u=t+int(t*t != k<<(2*p))
            lo+=min(v*t,v*u); hi+=max(v*t,v*u)
        if lo>0: return 1
        if hi<0: return -1
    raise ArithmeticError("precision not sufficient to certify the sign")
def ext(old,pair):
    if old is None: return pair
    a,b=old; x,y=pair
    return (x if order(x,a)<0 else a,y if order(y,b)>0 else b)
def subs(z):
    x=z
    while True:
        yield x
        if not x: break
        x=(x-1)&z
@cache
def pairs(B): return tuple((s,t) for s in subs(B) for t in subs(B^s))
@cache
def ix(B): return {st:i for i,st in enumerate(pairs(B))}
def pos(B,s,t): return ix(B)[s,t&~s]
# Mark i=1,...,h has bit 1<<i, an unmarked root uses bit 0 (integer 1).
@cache
def wiring(ia,la,ic,lc):
    x=1<<la; y=1<<lc; A=ia|x; C=ic|y; B=A|ic
    recipes=[]
    for s,t in pairs(B):
        sa=s&A; sc=s&ic; ta=t&A; tc=(t&ic) | (1 if lc==0 else 0)
        recipes.append(tuple((pos(A,sa | (x if i else 0), ta & (~x if j else -1)),
                              pos(C,sc | (y if j else 0), tc & (~y if i else -1)))
                             for i,j in product((0,1),repeat=2)))
    return recipes
@cache
def fuse(ia,la,ic,lc,va,vc):
    return tuple(min(va[i]+vc[j] for i,j in choices) for choices in wiring(ia,la,ic,lc))
def circuit(n,c):
    out={}
    templates=(((1,2),),) if c==1 else (((1,2),(2,3)),((1,2),(3,4)))
    for H in templates:
        h=max(max(e) for e in H)
        if h>n: continue
        q=[0]*(h+1); neigh=[0]*(h+1); allmarks=(1<<(h+1))-2
        for i,j in H:
            q[i]+=1; q[j]+=1; neigh[i]|=1<<j; neigh[j]|=1<<i
        for deg in product(*(range(q[i]+1,n) for i in range(1,h+1))):
            # Necessary tree handshake bounds, and template-automorphism symmetry.
            if sum(deg)-2*c+n-h>2*(n-1): continue
            if c==1 and deg[0]>deg[1]: continue
            if len(H)==2 and h==3 and deg[0]>deg[2]: continue
            if h==4 and (deg[0]>deg[1] or deg[2]>deg[3] or deg[:2]>deg[2:]): continue
            deg=(0,)+deg
            T=[{} for _ in range(n+1)]
            for l in range(h+1):
                if l==0 and h==n: continue
                I=(1<<l) if l else 0; B=1<<l
                fv=tuple(int(bool(s|t)) for s,t in pairs(B))
                for d in ((deg[l],) if l else range(1,n)):
                    T[1][I,l,d,0,fv]=((),())
            for m in range(2,n+1):
                for a in range(1,m):
                    for (ia,la,da,ta,va), (al,au) in T[a].items():
                        if ta+1+q[la]>da or da-(ta+1+q[la])>n-m: continue
                        for (ic,lc,dc,tc,vc), (cl,cu) in T[m-a].items():
                            if tc+1+q[lc]!=dc or ia&ic or neigh[la] & (1<<lc): continue
                            I=ia|ic
                            if m+h-I.bit_count()>n: continue
                            v=fuse(ia,la,ic,lc,va,vc)
                            key=I,la,da,ta+1,v
                            w=term(da,dc); pair=plus(plus(al,cl),w),plus(plus(au,cu),w)
                            T[m][key]=ext(T[m].get(key),pair)
            wh=()
            for i,j in H: wh=plus(wh,term(deg[i],deg[j]))
            for (I,l,d,t,v),(L,U) in T[n].items():
                if I!=allmarks or t+q[l]!=d: continue
                B=I|(1<<l); g=n+1
                for s in subs(I):
                    N=0
                    for i in range(1,h+1):
                        if s & (1<<i): N|=neigh[i]
                    g=min(g,v[pos(B,s,B&~N)])
                out[g]=ext(out.get(g),(plus(L,wh),plus(U,wh)))
    return out

def exhaustive(n,c):
    """No trees/marks/tables: enumerate edge subsets and test vertex subsets."""
    P=tuple(combinations(range(n),2)); N=(1<<n)-1; best={}; observed={}
    for E in combinations(P,n-1+c):
        adj=[0]*n
        for x,y in E: adj[x]|=1<<y; adj[y]|=1<<x
        reach=1
        while True:
            nxt=reach
            for x in range(n):
                if (reach>>x)&1: nxt |= adj[x]
            if nxt==reach: break
            reach=nxt
        if reach!=N: continue
        g=n
        for s in range(1,1<<n):
            if s.bit_count()>=g: continue
            z=s
            for i in range(n):
                if s & 1<<i: z|=adj[i]
            if z==N: g=s.bit_count()
        value=()
        for x,y in E: value=plus(value,term(adj[x].bit_count(),adj[y].bit_count()))
        best[g]=ext(best.get(g),(value,value)); observed[g]=observed.get(g,0)+1
    return best,observed

def test(limit):
    assert order(term(3,2),term(2,2))==1
    assert plus(term(1,1),term(1,1))==term(2,2)
    assert order((),term(1,1))==-1
    for n in range(3,limit+1):
        for c in (1,2):
            expected,counts=exhaustive(n,c)
            got=circuit(n,c)
            assert got==expected,(n,c,got,expected)
            if c==1:
                cyc=()
                for _ in range(n): cyc=plus(cyc,term(2,2))
                assert got[(n+2)//3][0]==cyc
            if c==2 and n>=5: assert order(*got[1])==-1
            print("n",n,"c",c,"gamma: labelled graphs",counts,"both extrema PASS")
    print("PASS: exact radical comparisons, actual domination, feasible strata, both extrema")
if __name__=="__main__": test(int(sys.argv[1]) if len(sys.argv)>1 else 5)
