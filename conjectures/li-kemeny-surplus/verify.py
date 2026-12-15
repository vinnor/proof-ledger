"""Exact finite certificate for the tricyclic specialization and small-box controls.
Python 3.12+, standard library. Run without optimization (assertions enabled).
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product, combinations
from math import ceil, floor, lcm

def inv(A):
    n = len(A)
    M = [[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j = next(j for j in range(i,n) if M[j][i])
        M[i],M[j] = M[j],M[i]
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(n):
            if j!=i and M[j][i]:
                M[j] = [x-M[j][i]*y for x,y in zip(M[j],M[i])]
    return [row[n:] for row in M]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def mv(A,x):
    return [dot(row,x) for row in A]

def cores(r):
    for h in range(1,2*r-1):
        U = range(h)
        for H in combinations_with_replacement(combinations_with_replacement(U,2),h+r-1):
            if min(sum(edge.count(i) for edge in H) for i in U)<3:
                continue
            C = {0}
            for _ in U:
                for e in H:
                    if C.intersection(e):
                        C.update(e)
            if len(C)!=h:
                continue
            if any(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in H)) < H
                   for p in permutations(U)):
                continue
            yield H

def bounds(H):
    return tuple(3 if a==b else 1+int((a,b) in H[:i]) for i,(a,b) in enumerate(H))

def transition(H):
    darts = [a for edge in H for a in (edge,edge[::-1])]
    P = []
    for i,(_,b) in enumerate(darts):
        ok = [int(b==u and j!=(i^1)) for j,(u,_) in enumerate(darts)]
        P.append([F(x,sum(ok)) for x in ok])
    return P

def data(H):
    P = transition(H)
    N = len(P)
    J = F(1,N)
    T = inv([[int(i==j)-p+J for j,p in enumerate(row)] for i,row in enumerate(P)])
    Z = [[x-J for x in row] for row in T]
    I = range(len(H))
    d = [Z[2*i][2*i]+Z[2*i+1][2*i+1] for i in I]
    B = [[sum((Z[2*i+a][2*j+b]+Z[2*j+b][2*i+a])/2
               for a,b in product(range(2),repeat=2))-int(i==j) for j in I] for i in I]
    return d,B

def score(db,x):
    d,B = db
    return 2*sum(x)*dot(d,x)-dot(x,mv(B,x))

def face(db,c,m,Fset):
    d,B = db
    j,*I = Fset
    u = list(c)
    u[j] += m-sum(c)
    A = [[B[i][l]-B[i][j]-B[j][l]+B[j][j] for l in I] for i in I]
    C = inv(A)
    b = [m*(d[i]-d[j])-dot([a-b for a,b in zip(B[i],B[j])],u) for i in I]
    z = mv(C,b)
    D = [sum(abs(t)*A[l][l] for l,t in enumerate(row))/2 for row in C]
    return u,j,I,z,D

def fill(u,j,I,z):
    x = list(u)
    for i,t in zip(I,z,strict=True):
        x[i] += t
        x[j] -= t
    return tuple(x)

def subsets(k):
    for s in range(1,k+1):
        yield from combinations(range(k),s)

star = ((0,0),(0,1),(1,2),(1,3),(2,2),(3,3))
chain = ((0,0),(0,1),(0,2),(1,1),(2,2))

def profile(H,db):
    X = []
    for A in subsets(len(H)):
        u,j,I,z,D = face(db,[0]*len(H),1,A)
        x = fill(u,j,I,z)
        if min(x)>=0:
            X.append((score(db,x),x))
    a,b = max(X)
    d,B = db
    g = [2*(t-y) for t,y in zip(d,mv(B,b))]
    loss = [max(g)-q for q in g]
    assert dot(b,loss)==0
    return a,dot(bounds(H),loss),loss

def brute(c,m):
    if len(c)==1:
        if m>=c[0]:
            yield (m,)
        return
    for t in range(c[0],m-sum(c[1:])+1):
        for v in brute(c[1:],m-t):
            yield (t,)+v

def finite(Hs,dbs,profs,m):
    best = -1
    win = []
    for i,H in sorted(enumerate(Hs),key=lambda pair:profs[pair[1]][0],reverse=True):
        a,b,_ = profs[H]
        if a*m*m-b*m<best:
            continue
        d,B = dbs[H]
        scale = lcm(*(v.denominator for row in B+[d] for v in row))
        ds = [int(scale*t) for t in d]
        Bs = [[int(scale*t) for t in row] for row in B]
        for x in brute(bounds(H),m):
            q = F(score((ds,Bs),x),scale)
            if q>best:
                win,best = [],q
            if q==best:
                win.append((i,x))
    return best,win

def expanded(H,x):
    v = 1+max(max(e) for e in H)
    edges = set()
    for (a,b),t in zip(H,x,strict=True):
        path = [a,*range(v,v+t-1),b]
        v += t-1
        for i,j in zip(path,path[1:]):
            edge = tuple(sorted((i,j)))
            if i==j or edge in edges:
                raise ValueError("non-simple subdivision")
            edges.add(edge)
    return sorted(edges)

def direct(H,x):
    # First-step hitting equations on actual arcs. No kernel identities.
    arcs = [e for edge in expanded(H,x) for e in (edge,edge[::-1])]
    N = len(arcs)
    U = []
    for a,b in arcs:
        row = [int(b==c and a!=d) for c,d in arcs]
        U.append([F(t,sum(row)) for t in row])
    hits = [0]*N
    for j in range(N):
        I = [i for i in range(N) if i!=j]
        M = [[int(i==k)-U[i][k] for k in I] for i in I]
        for i,row in zip(I,inv(M),strict=True):
            hits[i] += sum(row)
    assert len(set(hits))==1
    return hits[0]/N

def candidates(H,db,m):
    c = bounds(H)
    if m==sum(c):
        yield c
    for A in subsets(len(H)):
        if m<sum(c)+len(A):
            continue
        u,j,I,z,D = face(db,c,m,A)
        ranges = [range(max(1,floor(s)-ceil(t)),min(m-sum(c),floor(s)+ceil(t))+1)
                  for s,t in zip(z,D,strict=True)]
        for offsets in product(*ranges):
            x = fill(u,j,I,offsets)
            if x[j]>c[j]:
                yield x

def checks():
    if not __debug__:
        raise RuntimeError("assertions required")
    Hs = list(cores(3))
    assert len(Hs)==15
    dbs = {H:data(H) for H in Hs}
    profs = {H:profile(H,dbs[H]) for H in Hs}
    for H in Hs:
        a,b,l = profs[H]
        if H==star:
            assert a==F(55,9) and l==[0,F(10,3),F(10,3),F(10,3),0,0]
        else:
            assert a<=F(16,3) or (a==6 and b>=F(15,2))
        c = bounds(H)
        x = (c[0]+1,)+c[1:]
        assert direct(H,x)==score(dbs[H],x)/(2*sum(x))-F(1,2)
        for m in range(sum(c),sum(c)+4):
            X = list(brute(c,m))
            Y = set(candidates(H,dbs[H],m))
            assert Y<=set(X)
            vals = {x:score(dbs[H],x) for x in X}
            assert {x for x in X if vals[x]==max(vals.values())}<=Y
    for H,x in [(star,(2,1,1,1,3,3)),(Hs[4],(1,1,2,2))]:
        try:
            expanded(H,x)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted non-simple graph")
    assert Hs[4]==((0,1),)*4
    assert direct(star,(3,1,1,1,3,3))==F(757,24)-F(1,2)
    assert score(dbs[star],(5,1,1,1,3,3))<score(dbs[star],(4,1,1,1,4,3))
    print("PASS: first-hit equations on all 15 core types; 60 face-box controls; negative controls")
    exceptions = [
        ("01 02 03 12 13 23","111111",139),
        ("01 01 02 02 12","12121",F(2846,15)),
        ("00 01 02 12 12","31112",F(793,3)),
        ("00 01 12 12 12","31122",F(1857,5)),
        ("00 01 12 12 12","41122",F(2352,5)),
        ("00 01 02 11 22","31133",622)]
    for m in range(6,25):
        q,w = finite(Hs,dbs,profs,m)
        if m<12:
            edges,lengths,v = exceptions[m-6]
            H = tuple(tuple(map(int,s)) for s in edges.split())
            assert q==v and w==[(Hs.index(H),tuple(map(int,lengths)))]
        else:
            bal = ((m-3)//3,(m-2)//3,(m-1)//3)
            assert set(w)=={(Hs.index(star),(a,1,1,1,b,c)) for a,b,c in permutations(bal)}
            assert q==F(55,9)*m*m-10*m-3-F(10,9)*int(m%3!=0)
    print("PASS: tricyclic exceptions, all labelled length ties through m=24, tangent bounds,")
    print("      and at least three balanced-score interpolation points per residue")
if __name__=="__main__":
    checks()
