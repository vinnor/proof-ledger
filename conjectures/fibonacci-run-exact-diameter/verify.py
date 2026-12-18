#!/usr/bin/env python3
"""Exact recurrence, induced-graph BFS controls, and large witness checks. No dependencies."""
from collections import deque
from itertools import groupby
import re
import sys

if not __debug__:
    raise RuntimeError("verification requires Python assertions; do not optimize")

def steps(r, a):
    yield (-r if r > 0 else min(0,r+1), 0, 0)
    if r >= 0:
        yield r+1, a if r else 0, 1

def diameters(last):
    layer={(0,0,0,0):0}
    ans=[]
    for n in range(last+1):
        if n != len(ans):
            raise RuntimeError("recurrence dimension coverage is out of order")
        ans.append(max(v for (r,a,s,b),v in layer.items() if -2<=r<=1 and -2<=s<=1))
        if n==last: break
        nxt={}
        rem=last+2-(n+1)
        for (r,a,s,b),v in layer.items():
            for p,c,x in steps(r,a):
                if (p+1 if p>0 else -p)>rem: continue
                for q,e,y in steps(s,b):
                    if (q+1 if q>0 else -q)>rem: continue
                    g=max(0,min(p,q)-max(c,e)) if x and y else 0
                    l=(p,c+g); h=(q,e+g)
                    key=l+h if l<=h else h+l
                    val=v+x+y-2*g
                    if val>nxt.get(key,-100): nxt[key]=val
        layer=nxt
    if len(ans) != last+1:
        raise RuntimeError("incomplete recurrence dimension coverage")
    return ans

def runs(s):
    return [m.span() for m in re.finditer('1+',s)]

def valid(s):
    return re.fullmatch(r'0*(?:1+0+)*',s) is not None and all(
        z-a < (len(s) if i+1==len(R) else R[i+1][0])-z
        for R in [runs(s)] for i,(a,z) in enumerate(R))

def distance(a,b):
    # Independent run-by-run weighted noncrossing matching (sequence alignment).
    U,V=runs(a),runs(b)
    prev=[0]*(len(V)+1)
    for l,r in U:
        row=[0]
        for j,(s,t) in enumerate(V):
            row.append(max(row[-1],prev[j+1],prev[j]+max(0,min(r,t)-max(l,s))))
        prev=row
    return a.count('1')+b.count('1')-2*prev[-1]

def check_bfs(n,expected):
    S={i:(format(i,'0%db'%n) if n else '') for i in range(1<<n)}
    if list(S) != list(range(1<<n)):
        raise RuntimeError("BFS binary word coverage mismatch")
    S={i:s for i,s in S.items() if valid(s+'00')}
    adj={i:[j for k in range(n) if (j:=i^(1<<k)) in S] for i in S}
    mx=0
    sources=[]
    checked=0
    for i,s in S.items():
        d={i:0}; Q=deque([i])
        while Q:
            h=Q.popleft()
            for j in adj[h]:
                if j not in d: d[j]=d[h]+1; Q.append(j)
        assert len(d)==len(S)
        compared=set()
        for j,z in d.items():
            if j>=i:
                assert z==distance(s,S[j])
                compared.add(j)
                checked+=1
        if compared != {j for j in S if j>=i}:
            raise RuntimeError("BFS pair coverage mismatch")
        sources.append(i)
        mx=max(mx,max(d.values()))
    assert mx==expected
    if sources != sorted(S) or checked != len(S)*(len(S)+1)//2:
        raise RuntimeError("BFS source or aggregate coverage mismatch")
    return checked

def icbrt(N):
    l,h=0,N+1
    while h-l>1:
        m=(l+h)//2
        if m**3<=N:l=m
        else:h=m
    return l

def witness(N):
    t=icbrt(N)
    h,s=divmod(N-(t+1)*(t+2)//2,t+2)
    L=h+t+1+s
    def train(m):
        a,b=divmod(m,2*t+1)
        return ('1'*t+'0'*(t+1))*a+'0'*b
    A=['1'*h]; B=[train(h)]
    for i in range(1,t+1):
        A.append(str(1-i%2)*(h+i)); B.append(str(i%2)*(h+i))
    if t%2==0: A.append('0'*L); B.append(train(L))
    else: B.append('0'*L); A.append(train(L))
    return ''.join(A),''.join(B)

def main():
    if len(sys.argv)>2:
        raise SystemExit("usage: python3 -B verify.py [nonnegative last dimension]")
    last=int(sys.argv[1]) if len(sys.argv)>1 else 30
    if last<0:
        raise SystemExit("last dimension must be nonnegative")
    ds=diameters(last)
    reference=[(n,n-(0 if n<=4 else 1 if n<=13 else 2 if n<=26 else 3)) for n in range(31)]
    if [n for n,_ in reference] != list(range(31)):
        raise RuntimeError("reference dimension coverage mismatch")
    fig=[value for _,value in reference]
    assert ds[:31]==fig[:last+1]
    if last>=91:assert ds[91]==86
    bfs_dimensions=[]
    total=0
    for n in range(min(last,11)+1):
        total+=check_bfs(n,ds[n])
        bfs_dimensions.append(n)
    if bfs_dimensions != list(range(min(last,11)+1)):
        raise RuntimeError("BFS dimension coverage mismatch")
    witness_sizes=[]
    for N in list(range(64,1025))+[4095,4096,4097,10000,32768,100000]:
        a,b=witness(N); t=icbrt(N)
        assert len(a)==len(b)==N and valid(a) and valid(b) and a.endswith('00') and b.endswith('00')
        assert (a.count('1')+b.count('1')-distance(a,b))//2<=t
        assert N-distance(a,b)<=10*t+10
        witness_sizes.append(N)
    if witness_sizes != [*range(64,1025),4095,4096,4097,10000,32768,100000]:
        raise RuntimeError("witness size coverage mismatch")
    print("diameters:",*ds)
    print("unordered BFS pairs incl. diagonal:",total,"; witness dimensions:",len(witness_sizes))
if __name__=='__main__': main()
