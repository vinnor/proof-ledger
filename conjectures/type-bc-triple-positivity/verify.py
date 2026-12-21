#!/usr/bin/env python3
"""Finite controls only (not a proof). Python 3, standard library, exact arithmetic."""
from collections import deque
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product

def eid(n): return tuple(range(1,n+1))
def val(w,i): return w[abs(i)-1]*(1 if i>0 else -1)
def comp(u,v): return tuple(val(u,i) for i in v)
def sgns(w): return sum(i<0 for i in w)
def simple(n,i):
    a=list(eid(n))
    if i==0: a[0]=-1
    else: a[i-1],a[i]=a[i],a[i-1]
    return tuple(a)
@lru_cache(None)
def words(n):
    unit=eid(n); d={unit:()}; q=deque([unit]); ss=[simple(n,i) for i in range(n)]
    while q:
        a=q.popleft()
        for i,s in enumerate(ss):
            b=comp(a,s)
            if b not in d: d[b]=d[a]+(i,); q.append(b)
    return d
def extend(w,n): return w+tuple(range(len(w)+1,n+1))
def swap(n): return tuple(range(n+1,2*n+1))+eid(n)
def neg(r): return tuple(-a for a in r)
def basis(n,i,c=1): return tuple(c*(j==i) for j in range(n))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def act(w,r):
    a=[0]*len(r)
    for i,t in enumerate(w): a[abs(t)-1]+=r[i]*(1 if t>0 else -1)
    return tuple(a)
def pos(n,k):
    e=[basis(n,i) for i in range(n)]
    return ({add(e[j],neg(e[i])) for j in range(n) for i in range(j)}
           |{add(e[j],e[i]) for j in range(n) for i in range(j)}
           |{basis(n,i,k) for i in range(n)})
def coverage(n,k):
    N=2*n; allpos=pos(N,k); tau=swap(n)
    e=[basis(N,i) for i in range(N)]
    p={neg(act(tau,r)) for r in allpos}|{add(e[i],neg(e[j])) for i in range(n) for j in range(n) if i!=j}
    movers=({add(e[i],neg(e[n+j])) for i in range(n) for j in range(n)}
           |{add(e[i],e[j]) for i in range(n) for j in range(i)}
           |{basis(N,i,k) for i in range(n)})
    for w in words(n):
        tangent={neg(act(extend(w,N),r)) for r in allpos}
        assert tangent<=p|movers
        assert all(sum(r[:n])>0 for r in movers)
    if n == 2:
        # Deleting each necessary moving family, or the head Levi, really loses a tangent line.
        for family in ({add(e[i],neg(e[n+j])) for i in range(n) for j in range(n)},
                       {add(e[i],e[j]) for i in range(n) for j in range(i)},
                       {basis(N,i,k) for i in range(n)}):
            assert any(not {neg(act(extend(w,N),r)) for r in allpos} <= p | (movers-family)
                       for w in words(n))
        opposite={neg(act(tau,r)) for r in allpos}
        assert any(not {neg(act(extend(w,N),r)) for r in allpos} <= opposite | movers
                   for w in words(n))
    return len(words(n))
# Billey subword formula via exact accumulation over all reduced subwords.
def restrictions(a,t,k):
    n=len(t); wds=words(n); u=eid(n); dp={u:1}
    for i in wds[a]:
        def wt(j):
            b=u[j]; return t[abs(b)-1]*(1 if b>0 else -1)
        beta=k*wt(0) if i==0 else wt(i)-wt(i-1)
        si=simple(n,i); old=dp.copy()
        for v,m in old.items():
            v2=comp(v,si)
            if len(wds[v2])==len(wds[v])+1: dp[v2]=dp.get(v2,0)+m*beta
        u=comp(u,si)
    assert u==a
    return dp
def coefficients(y,z,k):
    n=len(y); W=list(words(n)); W.sort(key=lambda u:len(words(n)[u]))
    fixed={b:restrictions(b,y,k) for b in W}
    # tau inverse = tau. Evaluating tau(f) at (y,z) means f evaluated at (z,y).
    mixed={b:restrictions(comp(swap(n),extend(b,2*n)),z+y,k) for b in W}
    if y==z:
        assert all(mixed[b].get(extend(v,2*n),0)==fixed[b].get(v,0) for b in W for v in W)
    coeff={}
    for u,v in product(W,repeat=2):
        got={}
        for b in W:
            x=fixed[b].get(u,0)*mixed[b].get(extend(v,2*n),0)
            x-=sum(c*fixed[b].get(d,0) for d,c in got.items())
            c=Q(x,fixed[b][b]); assert c.denominator==1
            got[b]=int(c); coeff[u,v,b]=int(c)
    return coeff
def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a): return [list(row) for row in zip(*a)]
def short_check():
    # Ordered basis e1,e2,h,f1,f2; form (ei,fi)=1, (h,h)=1.
    n=5; I=[[int(i==j) for j in range(n)] for i in range(n)]
    F=[[0]*n for _ in range(n)]
    F[2][2]=F[0][3]=F[3][0]=F[1][4]=F[4][1]=1
    def x(i,t):
        a=[r[:] for r in I]
        a[i][2]=t; a[2][3+i]=-t; a[i][3+i]=-Q(t*t,2)
        assert matmul(tr(a),matmul(F,a))==F
        return a
    A,B=x(0,1),x(1,1)
    assert matmul(A,B)!=matmul(B,A)
    K=matmul(matmul(A,B),matmul(x(0,-1),x(1,-1)))
    expected=[r[:] for r in I]; expected[0][4]=-1; expected[1][3]=1
    assert K==expected # single long-root group of weight e1+e2
def main():
    short_check()
    print("B short-root matrices: preserve form, do not commute, commutator pure head sum")
    for k in (1,2):
        print(("B" if k==1 else "C"),"head fixed points covered at ranks 1..4:",[coverage(n,k) for n in range(1,5)])
    count=0
    for y,z in [((3,7),(1,-2)),((8,2),(-5,1)),((4,9),(-1,-3)),((3,7),(3,7))]:
        n=len(y); B=coefficients(y,z,1); C=coefficients(y,z,2)
        for (u,v,w),b in B.items():
            c=C[u,v,w]
            assert b==c*(Q(2)**(sgns(w)-sgns(u)-sgns(v)))
            if max(z)<=min(y) and min(y)>=0: assert min(b,c)>=0
            count+=1
        e=eid(n); s0=simple(n,0); s1=simple(n,1)
        assert B[s0,s0,s0]==y[0] and C[s0,s0,s0]==2*y[0]
        assert B[e,s1,e]==C[e,s1,e]==y[0]-z[0]
    # Two separate deliberate mistakes: omit the outer alphabet exchange,
    # or omit both the exchange and its ambient block translation.
    y,z=(3,7),(1,-2); e=eid(2); v=simple(2,1); b=comp(swap(2),extend(e,4))
    for k in (1,2):
        q=extend(v,4)
        assert restrictions(b,z+y,k).get(q,0)==2
        assert restrictions(b,y+z,k).get(q,0)==-2
        assert restrictions(e,y,k).get(v,0)==0
    print("Rank-two deletion, Levi, and independent-alphabet rejection controls passed.")
    print("B/C normalization pairs checked:",count,"(rank 2, all triples, four exact alphabets)")
    print("Controls pass; independent-alphabet integral positivity itself requires the proof.")
if __name__=='__main__': main()
