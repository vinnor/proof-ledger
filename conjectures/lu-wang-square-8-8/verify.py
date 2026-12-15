"""Exact finite controls for the Lu--Wang 8.8 certificate; not the proof."""
from itertools import combinations as pairs, product, permutations
from math import comb
if not __debug__: raise SystemExit('do not use -O')
def floor_n(t):
    a,b=0,3*t
    while b-a>1:
        k=(a+b)//2
        if (5*k)**3<=1331*t*t: a=k
        else: b=k
    assert (5*a)**3<=1331*t*t<(5*(a+1))**3
    return a
def rhs(n,t):return comb(n,2)+2*comb(n,3)+4*(n-1)*t
def gaps(t,n):return 4*t*t-rhs(n,t),(50*n)**3-109**3*t*t
samples=list(range(8000,20001))+[10**60+i for i in (-1,0,1)]
for t in samples:
    n=floor_n(t)
    assert n-1<t and min(gaps(t,n))>0
    for D in (1,2*n-1,2*n,2*n+1,10**100+1):
        m=max(n,(D+1)//2)
        assert max(n-1,2*m)==2*m>=D
assert floor_n(8000)==880 and gaps(8000,880)[0]==1101720
assert gaps(8000,872)[1]==0 and gaps(8000,900)[0]<0 and gaps(1000,220)[0]<0
print("t samples:",len(samples),"boundary gaps:",gaps(8000,880))
def wedges(n,A):
    return sum(comb(sum(v==i for u,v in A),2) for i in range(n))
E=list(pairs(range(5),2))
nw=0
for cases in product((0,1,2),repeat=len(E)):
    A=[e if ch==1 else e[::-1] for e,ch in zip(E,cases) if ch]
    assert wedges(5,A)<=10
    nw+=1
assert wedges(3,[(0,1),(1,0),(2,1),(2,0)])>1
print("K5 partial orientations:",nw)

def connected(B,E):
    if not B:return False
    S={next(iter(B))}
    while True:
        U=S|{u for u,v in E if u in B and v in S}|{v for u,v in E if v in B and u in S}
        if U==S:return S==B
        S=U
def model(parts,edges):
    t=len(parts)//2
    return (len(set.union(*parts))==sum(map(len,parts))
            and all(connected(B,edges) for B in parts)
            and all(any((u in A and v in B) or (v in A and u in B)
                        for u,v in edges) for A in parts[:t] for B in parts[t:]))
def check(n,t):
    E=list(pairs(range(n),2))
    L=[(i,j) for i,j in pairs(range(len(E)),2) if set(E[i])&set(E[j])]
    models=trees=repeats=cyclic=0
    for p in product(range(2*t+1),repeat=len(E)):
        if not set(range(2*t))<=set(p): continue
        B=[{i for i,x in enumerate(p) if x==j} for j in range(2*t)]
        if not model(B,L): continue
        models+=1
        S=[{v for i in b for v in E[i]} for b in B]
        cyclic+=any(len(b)>=len(s) for b,s in zip(B,S))
        a=[sum(v in s for s in S[:t]) for v in range(n)]
        b=[sum(v in s for s in S[t:]) for v in range(n)]
        c=[x+y for x,y in zip(a,b)]
        c2=sum(x*x for x in c)
        assert 4*t*t<=4*sum(x*y for x,y in zip(a,b))<=c2 and max(c)<=n-1
        choices=[[(root,T) for T in pairs([E[i] for i in b],len(s)-1)
                  if connected(s,T) for root in s] for b,s in zip(B,S)]
        assert all(choices)
        for P in product(*choices):
            trees+=1
            d=[0]*n; r=[0]*n; arcs=[]
            for root,T in P:
                r[root]+=1
                reached={root}
                while len(reached)<len(T)+1:
                    u,v=next((u,v) for u,v in T if (u in reached)!=(v in reached))
                    if v in reached:u,v=v,u
                    reached.add(v);d[v]+=1;arcs.append((u,v))
            repeats+=max(r)>1
            assert len({tuple(sorted(e)) for e in arcs})==len(arcs)
            assert sum(r)==2*t and [x+y for x,y in zip(d,r)]==c
            assert c2-sum(x*x for x in d)<=4*(n-1)*t
            assert wedges(n,arcs)<=comb(n,3) and c2<=rhs(n,t)
    return models,trees,repeats,cyclic
z=check(4,2)
assert z == (1800, 55872, 49680, 96)
assert check(3,2) == (0, 0, 0, 0)
print("L(K4), K2,2: labelled models, rooted selections, repeated-root selections, cyclic models:",z)

# K3,3 plus simplicial twins on edge (0,3).
core=set(product(range(3),range(3,6)))
A=[{i} for i in range(6)];A[0].update([6,7])
H=core|{(i,j) for i in (0,3) for j in (6,7)}
for order in permutations((6,7)):
    B=[s.copy() for s in A]
    assert model(B,H)
    for v in order:
        B[0].remove(v)
        assert model(B,H)
# Without clique neighbourhood deletion can erase a required adjacency.
bad=H-{(0,3)}
assert model(A,bad) and not model(B,bad)
# At degree exactly t a simplicial singleton can be essential.
# In the diamond, {2,3} and {0,1} are the two sides of a K2,2 model.
diamond={(0,1),(1,2),(0,2),(0,3),(1,3)}
assert sum(2 in e for e in diamond) == 2
assert model([{2},{3},{0},{1}],diamond)
assert not model([set(),{3},{0},{1}],{e for e in diamond if 2 not in e})
for n,m in product(range(2,7),range(1,6)):
    E=list(pairs(range(n),2))
    V=list(product(range(n),range(m)))
    N=[{k for k,e in enumerate(E) if i in e} for i,_ in V]
    assert all(len(U)==n-1 for U in N)
    assert all(sum(k in U for U in N)==2*m for k in range(len(E)))
    assert all(U&W for U,W in pairs(N,2))
    assert all(set(E[i])&set(E[j]) for U in N for i,j in pairs(U,2))
print("Simplicial tests, negative controls, 25 family instances: PASS")

