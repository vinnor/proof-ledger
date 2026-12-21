#!/usr/bin/env python3
"""Exact finite diagnostics for the tree critical-exponent estimate. Python standard library only."""
import random

def adj(edges):
    A=[[] for _ in range(len(edges)+1)]
    for i,j in edges:
        A[i].append(j); A[j].append(i)
    return A

def bfs(A,r):
    p={r:-1}; d={r:0}; order=[r]
    for i in order:
        for j in A[i]:
            if j not in p:
                p[j]=i; d[j]=1+d[i]; order.append(j)
    return p,d,order

def sub(A,r):
    p,d,o=bfs(A,r); s=[1]*len(A)
    for i in o[:0:-1]:
        s[p[i]]+=s[i]
    return p,d,s

def centroids(A):
    n=len(A); p,d,s=sub(A,0)
    return [i for i in range(n) if max([n-s[i]]+[s[j] for j in A[i] if p[j]==i]) * 2<=n]

def canon(A):
    def encode(i,p):
        return '('+''.join(sorted(encode(j,i) for j in A[i] if j!=p))+')'
    return min(encode(c,-1) for c in centroids(A))

def pathdiam(A):
    _,d,_=bfs(A,0); u=max(d,key=d.get)
    p,d,_=bfs(A,u); i=max(d,key=d.get); path=[i]
    while i!=u:
        i=p[i]; path.append(i)
    return path

def check_root(A,r,strict=None):
    n=len(A); p,d,s=sub(A,r); mids=[i for i in range(n) if d[i]>=2]; m=len(mids)
    D=len(pathdiam(A))-1; anc=sum(s[i]-1 for i in range(n) if i!=r)
    assert anc==sum(d[i]-1 for i in mids)<=m*D
    edges=[n-2*s[i] for i in range(n) if i!=r]
    gps={i:n-s[p[i]]-s[i] for i in mids}
    if strict is not None:
        assert all(n-2*s[i]==strict[tuple(sorted((p[i],i)))] for i in range(n) if i!=r)
        assert all(gps[i]==strict[tuple(sorted((p[p[i]],i)))] for i in mids)
    den=n-2; short=0
    for a in (1,2,3,6):
        E=sum(i**a for i in edges); loss=(n-1)*den**a-E
        assert loss<=2*a*anc*den**(a-1)
        if n<16*a: continue
        large=[i for i in mids if s[i]*8*a>n]
        assert n*len(large)<=16*a*m*D
        for i in mids:
            if s[i]*8*a<=n:
                assert 4*2**a*gps[i]**a>=3*den**a
        if D*64*a*2**a<=n and m:
            short+=1
            assert 16*2**a*loss<=m*den**a
            assert E+sum(i**a for i in gps.values())>(n-1)*den**a
    return short

def all_dist(A): return [bfs(A,i)[1] for i in range(len(A))]

def strictpairs(A,T):
    n=len(A); out={}
    for i in range(n):
        for j in range(i+1,n):
            out[i,j]=abs(sum((T[k][i]<T[k][j])-(T[k][i]>T[k][j]) for k in range(n)))
    return out

def small():
    counts=[1,1,1,2,3,6,11,23,47,106,235]; reps=[[]]; total=pairs=roots=0
    for n in range(2,12):
        new={}
        for E in reps:
            for i in range(n-1):
                edges=E+[(i,n-1)]; A=adj(edges); new.setdefault(canon(A),edges)
        reps=list(new.values()); assert len(reps)==counts[n-1]
        if n<3: continue
        for E in reps:
            A=adj(E); T=all_dist(A); b=strictpairs(A,T); total+=1; pairs+=len(b)
            for c in centroids(A):
                check_root(A,c,b); roots+=1
            base=(n-1)*(n-2)**2
            if n==11:
                assert (sum(x*x for x in b.values())==base)==(max(map(len,A))==n-1)
                assert sum(x*x for x in b.values())>=base
            assert sum(v==n-2 for v in b.values())==sum(len(z)==1 for z in A)
    return total,pairs,roots

def pathcase(A):
    path=pathdiam(A); D=len(path)-1; n=len(A); assert D>=16
    p,d,s=sub(A,path[-1]); left=[s[i] for i in path[:-1]]
    assert all(x<y for x,y in zip(left,left[1:]))
    T=all_dist(A)
    bad=sum(abs(2*k-n)*8<D for k in left)
    assert 8*bad<=D+8
    cert=set(); good=0
    for i,k in enumerate(left,1):
        if not (D<=4*i<=3*D and 8*abs(2*k-n)>=D): continue
        good+=1
        for j in range(min(i,D-i+1)):
            u,v=path[i-1-j],path[i+j]
            key=tuple(sorted((u,v))); assert key not in cert; cert.add(key)
            actual=abs(sum((T[w][u]<T[w][v])-(T[w][u]>T[w][v]) for w in range(n)))
            assert actual==abs(2*k-n) and 8*actual>=D
    assert 4*good>=D and 32*len(cert)>=D**2
    return len(cert)

if __name__=='__main__':
    print('unlabeled trees, strict pairs, centroid choices:',*small())
    rng=random.Random(365); paths=0; cert=0
    for D in (16,17,18,19,20,31,32,33,48,65):
        for flavor in range(4):
            edges=[(i,i+1) for i in range(D)]
            if flavor:
                for t in range(D//2):
                    i= 1 if flavor==1 else (D//2 if flavor==2 else rng.randrange(1,D))
                    edges.append((i,len(edges)+1))
            cert+=pathcase(adj(edges)); paths+=1
    print('long/decorated paths, strict-count odd-pair certifications:',paths,cert)
    A=adj([(0,i) for i in range(1,2048)]+[(1,2048)])
    assert centroids(A)==[0] and check_root(A,0)==2
    print('short-regime nonstar: n=2049, actual edge-distance-two dominance at a=1,2')
    # Incorrect universal claims: edge terms alone suffice; arbitrary midpoint
    # edges have large imbalance; every non-star has normalized F(2)>=n−1.
    A=adj([(0,1),(1,2),(2,3)])
    b=strictpairs(A,all_dist(A))
    assert sum(b[i,i+1]**2 for i in range(3))<3*2**2
    assert b[0,3]==0 and sum(v*v for v in b.values())<3*2**2
    # Long-case asymptotic lower bound has correct sign for some huge n using
    # exact base-two logarithms of powers of two (a=2^j and L=2*a^2).
    for j in (5,6,7,8):
        a=2**j; L=2*a*a
        assert L-5-(a+2)*(a+6+j)-3*a>0
    print('negative controls and exact logarithmic sanity controls: PASS')
