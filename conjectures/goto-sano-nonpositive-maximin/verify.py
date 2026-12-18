"""Exact small-instance and local Hall-table controls. Python 3.12, stdlib."""
from itertools import product, combinations_with_replacement

def comp(n,k):
    if k==1:
        yield (n,); return
    for j in range(n+1):
        for tail in comp(n-j,k-1): yield (j,)+tail

def ranktables(n,c,N,Q,p):
    k=len(Q); d=N-n
    opts=[]
    for z in Q:
        A=z-((d-p+1)//2); B=z-(d+p)//2
        o=[(0,0,max(0,min(n,A)))]
        if max(0,B)<=n: o.append((1,max(0,B),n))
        if max(0,B)<=min(n,A): o.append((2,max(0,B),min(n,A)))
        opts.append(o)
    out=set()
    for modes in product(*opts):
        L=[e[1] for e in modes]; H=n-sum(L)
        K=[c-sum(l for l,(g,_,_) in zip(L,modes) if g==0),
           n-c-sum(l for l,(g,_,_) in zip(L,modes) if g==1), H]
        if min(K)<0: continue
        def b(mask):
            s=[0]*3; ell=0
            for j,(g,l,u) in enumerate(modes):
                if mask>>j&1: s[g]+=u-l; ell+=l
            return ell+min(H,sum(min(v,w) for v,w in zip(s,K)))
        if b(2**k-1)==n: out.add(tuple(b(mask) for mask in range(2**k)))
    return out

def hall(parts,k,p):
    N=sum(n for n,c in parts)
    for Q in comp(N,k):
        if tuple(sorted(Q,reverse=True))!=Q: continue
        demands=[sum(v for j,v in enumerate(Q) if mask>>j&1) for mask in range(2**k)]
        tables=[ranktables(n,c,N,Q,p) for n,c in parts]
        for T in product(*tables):
            if all(sum(w)>=d for w,d in zip(zip(*T),demands)): return True
    return False

def direct(parts,k):
    rows=[(i,j<c) for i,(n,c) in enumerate(parts) for j in range(n)]
    best=-len(rows)
    for P in product(range(k),repeat=len(rows)):
        if P[0]!=0: continue
        v=[]
        for a,(i,C) in enumerate(rows):
            val=sum((1 if P[b]==P[a] else -1) for b,(j,_) in enumerate(rows) if i!=j)
            v.append(val if C else -val)
        best=max(best,min(v))
    return best

if __name__=='__main__':
    cases=0; hits=set()
    for sizes in [(1,1,1),(1,1,2),(1,2,2),(1,1,3),(1,1,1,2)]:
        for cs in product(*(range(n+1) for n in sizes)):
            parts=list(zip(sizes,cs))
            if parts!=sorted(parts): continue
            for k in (2,3):
                opt=direct(parts,k)
                for p in (0,1): assert hall(parts,k,p)==(opt>=-p),(parts,k,p,opt)
                cases+=1; hits.add(opt)
    assert {-2,-1,0}<=hits,hits
    print('PASS',cases,'games; both thresholds; optima',sorted(hits))
