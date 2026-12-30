#!/usr/bin/env python3
"""Standalone exact replay for Nakamura C5. Python 3.12 standard library.
Usage: python3 verify.py [--section short|five|small|middle|large].
With no arguments all sections run. Source modules below are literal,
uncompressed Python; installed in memory solely to keep the file standalone."""
import sys, types, argparse

def module(name,code):
    m=types.ModuleType(name);sys.modules[name]=m
    exec(compile(code,'<C5:'+name+'>','exec'),m.__dict__)
    return m

large=module('large',r'''
"""Finite shape census plus rational universal-constant checks for k>=20."""
from itertools import combinations,product
from math import factorial, comb,gcd
from fractions import Fraction as Q
from functools import lru_cache
def red(a):
    d={x:i for i,x in enumerate(sorted(a))}
    return tuple(d[x] for x in a)
def rot(p):return p[1:]+p[:1]
def nb(p):
    k=len(p); f=red(p[1:]); b=red(p[:-1])
    return {tuple(x+(x>=j) for x in f)+(j,) for j in range(k)}|{(j,)+tuple(x+(x>=j) for x in b) for j in range(k)}
def pair(p,q,s):
    l=p[s:];r=q[:-s]
    if red(l)!=red(r):return 0
    a=[0]*(len(l)+1);b=a.copy()
    for x in p[:s]:a[sum(y<x for y in l)]+=1
    for x in q[-s:]:b[sum(y<x for y in r)]+=1
    from math import prod
    return prod(comb(i+j,i) for i,j in zip(a,b))
def high(k):
    # Symmetry by complement permits only the increasing loop in seed stage.
    I=tuple(range(k));D=I[::-1];seen=set()
    def add(p,q,r):
        if len({p,q,r})==3:seen.add(tuple(sorted((p,q,r))))
    for q in nb(I)-{I}:
        for r in nb(q)|nb(I):add(I,q,r)
    for e in [-3,-2,-1,1,2,3]:
        if gcd(k,e)>1:continue
        for c in [pow(e,-1,k),-pow(e,-1,k)]:
            for a in range(k):
                p=tuple((a+c*j)%k for j in range(k));q=rot(p);r=rot(q)
                add(p,q,r)
                if red(q[1:])==red(p[:-1]):
                    for t in nb(p)|nb(q)|{I,D}:add(p,q,t)
    @lru_cache(None)
    def adj(p,q):return int(red(p[1:])==red(q[:-1]))*(1+(p[0]==q[-1]))
    ans=[T for T in seen if sum(adj(p,q) for p,q in product(T,repeat=2))>=5]
    return ans
def main():
    b=Q(1001,1000)
    assert b*(4+Q(33,22)+Q(180,22*23)/(1-Q(4,24)))<Q(599,100)
    assert b*(5+Q(54,62)/(1-Q(4,63)))<Q(599,100)
    for k in range(20,60):
        I=tuple(range(k));B={I,rot(I),I[-1:]+I[:-1]};D={tuple(k-1-x for x in p) for p in B}
        best=0
        for T in high(k):
            w=sum(pair(p,q,1) for p,q in product(T,repeat=2))
            if w>5:
                assert w==6 and set(T) in (B,D);continue
            u=sum(pair(p,q,2) for p,q in product(T,repeat=2))
            best=max(best,u)
            assert b*(5+Q(u,k+2)+Q(180,(k+2)*(k+3))/(1-Q(4,k+4)))<Q(599,100),(k,T,u)
        print(k,best,flush=True)
''')

periods=module('periods',r'''
from itertools import permutations
def ext(seq,v):return tuple(x+(x>=v) for x in seq)+(v,)
def nex(p,d):
 # p length n-1 has d self-overlap; extension possible if appended rank relative to p[d:] matches the rank of p[-d] among p[:-d].
 n=len(p)+1
 a=sum(x<p[-d] for x in p[:-d]);ss=sorted(p[d:])
 # number of p[d:] less than inserted v must equal a.
 lo=0 if a==0 else ss[a-1]+1
 hi=n-1 if a==len(ss) else ss[a]
 return (ext(p,v) for v in range(lo,hi+1))
def per(n,d):
 L=list(permutations(range(d)))
 for i in range(d+1,n+1):L=[z for p in L for z in nex(p,d)]
 return L
''')

middle=module('middle',r'''
"""Exact overlapping-word certificates for 9<=k<=19."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import comb,factorial as F
from large import red,rot,nb,pair
from periods import per,ext
@lru_cache(maxsize=400_000)
def sec(p,s,tail):return red(p[s:] if tail else p[:-s])
def compat(p,q,s):return sec(p,s,1)==sec(q,s,0)
def rotate(p,s):return p[s:]+p[:s]
def score(T):return sum(1+(p[0]==q[-1]) for p,q in product(T,repeat=2) if compat(p,q,1))
def E(T,s):return sum(compat(p,q,s) for p,q in product(T,repeat=2))
def cap(k,s,e=9):
    if s==1:return 2*e
    t=2 if k>3*s else 3 if k>2*s else 9
    return (e+min(t,e))*comb(2*s,s)//2
def nb_s(p,s):
    k=len(p);x=sec(p,s,1);y=sec(p,s,0)
    for vals in permutations(range(k),s):
        rem=[i for i in range(k) if i not in vals]
        yield tuple(rem[i] for i in x)+vals
        yield vals+tuple(rem[i] for i in y)
def candidates(k):
    I=tuple(range(k));D=I[::-1]
    # All triples with large s-overlap incidence E_s>=6 contain two loops
    # at the SAME (k-s)-word vertex and have third edge incident with it.
    def big(s):
        H=defaultdict(list)
        for p in per(k,s):H[sec(p,s,1)].append(p)
        for L in H.values():
            if len(L)<2:continue
            if k>=10:
                # Here the generic limits are 6 and 7. Two loops at x and
                # a nonloop incident with x have exactly 6 compositions,
                # so only three loops at x can violate either limit.
                yield from combinations(L,3)
                continue
            for p,q in combinations(L,2):
                for r in nb_s(p,s):yield p,q,r
    if k<=12:
        for s in (2,3):
            yield from big(s)
    # W>=4 and one true loop. A size-two non-loop component contributes
    # at most 3. If disconnected with a lone loop and such a component,
    # the pair must be reciprocal, and is covered in next block.
    for q in nb(I)-{I}:
        for r in nb(q)|nb(I)|{D}:yield I,q,r
    # Nonmonotone reciprocal pairs are two-periodic; find reciprocal partners
    # as edges opposite in the overlap graph. A third nonloop must be adjacent.
    L=per(k,2);H=defaultdict(list)
    for p in L:H[sec(p,1,0),sec(p,1,1)].append(p)
    for (x,y),A in H.items():
        for p,q in product(A,H.get((y,x),())):
            if p>=q:continue
            for r in nb(p)|nb(q)|{I,D}:yield p,q,r
    # A triangle without a reciprocal and without a loop, having at least
    # 3 composable ordered pairs, must be a directed 3-cycle.
    L=per(k,3);H=defaultdict(list)
    for p in L:H[sec(p,1,0)].append(p)
    for p in L:
        for q in H[sec(p,1,1)]:
            if p==q:continue
            for r in H[sec(q,1,1)]:
                if compat(r,p,1):yield p,q,r
    # A pair of double arcs not in earlier families is two successive rotations.
    # Only unexpected length-(k-2) incidences need checking.
    seeds=set()
    for s in (2,3,4):
        for z in per(k,s):seeds.add(min(rotate(z,i) for i in range(k)))
    for t in [I[:-1],D[1:]]:
        for v in range(k):
            z=ext(red(t),v);seeds.add(min(rotate(z,i) for i in range(k)))
    for z in seeds:
        R=[rotate(z,i) for i in range(k)]
        for i,p in enumerate(R):
            T=(p,R[(i+1)%k],R[(i+2)%k])
            if any(compat(T[a],T[b],2) for a,b in product(range(3),repeat=2) if (a,b)!=(0,2)):yield T
def core(p,q,s,T):
    if not compat(p,q,s):return 0
    k=len(p);mid=sorted(range(s,k),key=p.__getitem__)
    left=[[] for _ in range(k-s+1)];right=[[] for _ in left]
    for i in sorted(range(s),key=p.__getitem__):left[sum(p[t]<p[i] for t in mid)].append(i)
    for j in sorted(range(k,k+s),key=lambda u:q[u-s]):right[sum(q[t-s]<q[j-s] for t in mid)].append(j)
    parts=[]
    for a,b in zip(left,right):
        vv=[]
        for subset in combinations(range(len(a)+len(b)),len(a)):
            A=iter(a);B=iter(b);vv.append(tuple(next(A) if j in subset else next(B) for j in range(len(a)+len(b))))
        parts.append(vv)
    ans=0
    for arr in product(*parts):
        ords=[]
        for v,t in zip(arr,mid):ords.extend(v);ords.append(t)
        ords.extend(arr[-1]);word=[0]*(k+s)
        for t,i in enumerate(ords):word[i]=t
        if not any(red(word[j:j+k]) in T for j in range(1,s)):ans+=1
    return ans
def data(k):
    p=Q(3,F(k));b=1-Q(21,20)*p
    assert p<= (1-b)*b**(k-1)
    hB=(p-Q(6,F(k+1))+p*p*b**-k)*b**-(k-1)
    return (p-hB)*F(k+1),[None]+[Q(F(k+1),F(k+s))*b**-s for s in range(1,k)]
@lru_cache(None)
def integer_budget(k):
    # Clear denominators ONCE for this pattern length; preserve every inequality.
    from math import lcm
    H,a=data(k)
    den=lcm(H.denominator,*(x.denominator for x in a[1:]))
    A=[0]+[int(x*den) for x in a[1:]]
    tail=[0]*(k+1)
    for s in reversed(range(2,k)):tail[s]=tail[s+1]+A[s]*cap(k,s)
    return int(H*den), A, tail

@lru_cache(maxsize=250_000)
def joint(p,q,s):
    return pair(p,q,s)

def checkT(T,rhs,a):
    k=len(T[0]); H,A,tail=integer_budget(k); u=A[1]*score(T)
    for s in range(2,k):
        if u+tail[s]<=H:return True
        # A full endpoint count upper-bounds the nearest count at this shift.
        # Use that cheaper upper bound only if it already certifies the whole sum.
        pairs=tuple((p,q) for p,q in product(T,repeat=2) if compat(p,q,s))
        if u+A[s]*sum(joint(p,q,s) for p,q in pairs)+tail[s+1]<=H:return True
        u+=A[s]*sum(core(p,q,s,T) for p,q in pairs)
    return u<=H
def main(k):
    rhs,a=data(k)
    # All non-exceptional W<=3 triples. For k>=13 no restriction.
    es={2:(5 if k==9 else 6),3:(5 if k==9 else 7)} if k<=12 else {}
    assert 3*a[1]+sum(a[s]*cap(k,s,es.get(s,9)) for s in range(2,k))<=rhs
    assert 4*a[1]+6*a[2]+sum(a[s]*cap(k,s) for s in range(3,k))<=rhs
    I=tuple(range(k));B={I,rot(I),rotate(I,k-1)};D={tuple(k-1-x for x in p) for p in B}
    count=0;seen=set()
    for t in candidates(k):
        T=tuple(sorted(t))
        if len(set(T))<3 or T in seen:continue
        if score(T)<=3 and all(E(T,s)<=e for s,e in es.items()):continue
        seen.add(T)
        if set(T) in (B,D):continue
        assert checkT(T,rhs,a),(k,T)
        count+=1
    print('k',k,'checked exceptional triples',count,flush=True)
''')

finite=module('finite',r'''
"""Pure-Python heavy-pair sieve, k=6,7,8. All arithmetic is integral."""
from collections import defaultdict
from itertools import permutations
from math import comb, ceil
from array import array
from bisect import bisect_left
from middle import data,cap,checkT,rotate,red
def main(k):
    S=3 if k<=7 else 2
    rhs,a=data(k);sc=10**9;R=int(sc*(rhs-sum(a[j]*cap(k,j) for j in range(S+1,k))));w=[0]+[ceil(sc*a[j]) for j in range(1,S+1)]
    P=list(permutations(range(k)));N=len(P)
    # Row of g(i,j)+g(j,i) is generated separately using both prefix and suffix
    # buckets. Store sorted columns and weights as packed arrays.
    L=[None];U=[None];X=[None];Y=[None];lt=[None];ut=[None]
    for s in range(1,S+1):
        l=defaultdict(list);u=defaultdict(list);xx=[];yy=[];ll=[];uu=[]
        for i,p in enumerate(P):
            h=p[s:];t=p[:-s];hi=red(h);ti=red(t);ll.append(hi);uu.append(ti);l[hi].append(i);u[ti].append(i)
            xx.append(tuple(sum(y<x for y in h) for x in p[:s]))
            yy.append(tuple(sum(y<x for y in t) for x in p[-s:]))
        L.append(l);U.append(u);X.append(xx);Y.append(yy);lt.append(ll);ut.append(uu)
    # Encode the two gap multisets and reduce repetitive product/binomial work.
    from functools import lru_cache
    @lru_cache(None)
    def shuffle(x,y):
        z=1
        for i in set(x):z*=comb(x.count(i)+y.count(i),x.count(i))
        return z
    C=[];G=[];D=[]
    for i in range(N):
        row=defaultdict(int)
        for s in range(1,S+1):
            for j in U[s][lt[s][i]]:row[j]+=w[s]*shuffle(X[s][i],Y[s][j])
            for j in L[s][ut[s][i]]:row[j]+=w[s]*shuffle(X[s][j],Y[s][i])
        diag=row.pop(i,0);assert diag%2==0;D.append(diag//2)
        cols=sorted(row);C.append(array('I',cols));G.append(array('q',(row[j] for j in cols)))
    def get(i,j):
        c=C[i];t=bisect_left(c,j)
        return G[i][t] if t<len(c) and c[t]==j else 0
    best=sorted(range(N),key=D.__getitem__,reverse=True)
    # Heavy adjusted pairs with zero off-diagonal are handled explicitly,
    # without assuming an absent-edge bound.
    bad=set();heavy=0
    for i in range(N):
        def handle(j,b):
            nonlocal heavy
            if j<=i or 3*(2*b+D[i]+D[j])<=2*R:return
            heavy+=1;v=b+D[i]+D[j]
            def test(t):
                if t not in (i,j) and v+D[t]+get(i,t)+get(j,t)>R:bad.add(tuple(sorted((i,j,t))))
            for t in C[i]:test(t)
            for t in C[j]:test(t)
            for t in best:
                if v+D[t]<=R:break
                test(t)
        for j,b in zip(C[i],G[i]):handle(j,b)
        for j in best:
            if 3*(D[i]+D[j])<=2*R:break
            if j>i and get(i,j)==0:handle(j,0)
    I=P[0];B={I,rotate(I,1),rotate(I,k-1)};D0={tuple(k-1-x for x in p) for p in B}
    failed=[]
    for ids in sorted(bad):
        T=tuple(P[x] for x in ids)
        if set(T) in (B,D0):continue
        assert checkT(T,rhs,a),(k,ids)
    print('k',k,'pure Python: heavy pairs',heavy,'local exceptions including B',len(bad),flush=True)
''')

k5verify=module('k5verify',r'''
"""Exact certificate for Nakamura C5 at k=5; Python 3 stdlib."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from math import factorial

def red(p):
    return tuple(sorted(range(len(p)),key=p.__getitem__)) # order of POSITIONS; same iff same pattern

def setup(k):
    ps=list(permutations(range(k)))
    idx={red(p):i for i,p in enumerate(ps)}
    sym=[[idx[red(q)] for q in (p,p[::-1],tuple(k-1-x for x in p),tuple(k-1-x for x in p[::-1]))] for p in ps]
    return ps,idx,sym

def bags(k,idx):
    tables=[]
    for s in range(1,k):
        v=defaultdict(lambda:defaultdict(int))
        for w in permutations(range(k+s)):
            x=idx[red(w[:k])];y=idx[red(w[s:])]
            m=set(idx[red(w[i:i+k])] for i in range(1,s))
            if x in m or y in m:continue
            m=sum(1<<p for p in m)
            v[x,y][m]+=1
        tables.append({xy:tuple(h.items()) for xy,h in v.items()})
    return tables

def main():
    k=5;ps,idx,sym=setup(k);g=bags(k,idx)
    p=Q(3,factorial(k)); h=Q(29,1000);l=Q(1732,100000)
    assert p<=(1-h)**(k-1)*h
    r=tuple(range(k));B=tuple(sorted(idx[red(t)] for t in (r,r[1:]+r[:1],r[-1:]+r[:-1])))
    def orbit(t):return min(tuple(sorted(sym[x][j] for x in t)) for j in range(4))
    B=orbit(B)
    # The finite set of exact inequalities is linear in integer count vector.
    from math import lcm
    tests=[]
    for j in range(1,2*k+1):
        d=min(k-1,j-1); rhs=p-l*(1-l)**d
        co=[(1-h)**-min(s,max(0,j-k))/factorial(k+s) if s<j else Q(0) for s in range(1,k)]
        den=lcm(rhs.denominator,*(v.denominator for v in co))
        tests.append((int(rhs*den),[int(c*den) for c in co]))
    count=0; best=0
    for T in combinations(range(len(ps)),3):
        if T!=orbit(T) or T==B:continue
        mask=sum(1<<i for i in T);pairs=list(product(T,repeat=2))
        cs=[sum(v for xy in pairs for m,v in table.get(xy,()) if not m&mask) for table in g]
        assert all(sum(a*b for a,b in zip(cs,co))<=rhs for rhs,co in tests),(T,cs)
        best=max(best,cs[0]);count+=1
    assert (count,best)==(70335,5)
    print('competitor orbits',count,'max adjacent score',best,flush=True)
    return k,ps,idx,B,l


def bernstein(k,idx,B,l):
    # Count completions conditional on absolute ranks of first k-1 entries.
    # For each boundary b and a candidate rank j in its complement delete
    # the first position (for restriction) or delete j (degree elevation).
    N=16; mask=set(B)
    C={b:1 for b in permutations(range(k-1))}
    upper=0
    for n in range(k, N+1):
        F={}; low=True
        for b in permutations(range(n),k-1):
            a=e=0
            for j in range(n):
                if j in b:continue
                if idx[red(b+(j,))] not in mask:
                    a+=C[tuple(x-(x>b[0]) for x in b[1:]+(j,))]
                if n==N:
                    e+=C[tuple(x-(x>j) for x in b)]
            F[b]=a
            if n==N and a*l.denominator<e*(l.denominator-l.numerator):low=False
        total=sum(F.values()); C=F
        if n==k+1:
            # inclusion-exclusion upper for all non-equivalent triples
            upper=Q(factorial(n)-6*n+5,factorial(n))
        if n>=k+1:
            assert Q(total,factorial(n))>=upper
            upper*=1-l
        if n==N:assert low
    print('B: boundary coefficients certified at n',N,'count',total)
''')

short=module('short',r'''
"""Exact boundary transfer certificate for k=3,4."""
from itertools import permutations,combinations
from math import factorial
from fractions import Fraction
from large import red
def main(k):
    N=15 if k==3 else 12
    patterns=list(permutations(range(k)));idx={p:i for i,p in enumerate(patterns)}
    def orb(T):
        T=[patterns[x] for x in T]
        return min(tuple(sorted(idx[tuple(k-1-a if c else a for a in (p[::-1] if r else p))] for p in T)) for c in (0,1) for r in (0,1))
    I=patterns[0];B=orb([0,idx[I[1:]+I[:1]],idx[I[-1:]+I[:-1]]])
    prev={b:i for i,b in enumerate(permutations(range(k-1)))};levels=[]
    for n in range(k,N+1):
        now=list(permutations(range(n),k-1));rows=[]
        for b in now:
            v=[]
            for j in range(n):
                if j not in b:
                    x=prev[tuple(i-(i>b[0]) for i in b[1:]+(j,))]
                    y=prev[tuple(i-(i>j) for i in b)]
                    v.append((x,y,1<<idx[red(b+(j,))]))
            rows.append(v)
        levels.append(rows);prev={v:i for i,v in enumerate(now)}
    def calc(T):
        mask=sum(1<<x for x in T);C=[1]*factorial(k-1);res={}
        for n,rows in enumerate(levels,k):
            D=[];lo=10**6;hi=0
            for vv in rows:
                a=e=0
                for x,y,m in vv:
                    e+=C[y];a+=C[x] if not(mask&m) else 0
                if e:
                    lo=min(lo,a*10**6//e);hi=max(hi,(a*10**6+e-1)//e)
                else:assert a==0
                D.append(a)
            C=D;res[n]=(sum(D),lo,hi)
        return res
    R=calc(B);G=sorted({orb(T) for T in combinations(range(len(patterns)),3)}-{B});un=[]
    for T in G:
        C=calc(T);lo=0;hi=10**6;passed=False
        for n in range(k,N+1):
            assert C[n][0]<=R[n][0]
            lo=max(lo,R[n][1]);hi=min(hi,C[n][2])
            if hi<=lo:passed=True;break
        if not passed:
            assert k==3 and T==orb((0,1,5))
            # At n>=16 compare n to n-8 using independent 8-blocks.
            assert R[8][1]>=600000 and Fraction(C[8][0],factorial(8))<=Fraction(3,5)**8
            un.append(T)
    assert (len(G),len(un))==((5,1) if k==3 else (535,0))
    print('k',k,'competitor orbits',len(G),'disjoint-block exceptions',len(un),flush=True)
''')


def controls():
    """Direct small-host controls independent of the overlap/transfer recurrences."""
    if not __debug__:
        raise SystemExit("Replay requires assertions; do not use Python -O.")
    from itertools import permutations
    from math import factorial
    def avoid(T, n):
        k=len(next(iter(T)))
        return sum(all(large.red(w[i:i+k]) not in T for i in range(n-k+1))
                   for w in permutations(range(n)))
    I=(0,1,2)
    B={I,(1,2,0),(2,0,1)}
    T={I,(0,2,1),(2,1,0)}
    assert avoid(B,2)==avoid(T,2)==factorial(2)
    assert avoid(B,3)==avoid(T,3)==3
    assert avoid(B,8)==2176 and avoid(T,8)==153
    # Reversing this comparison is false: the control must detect the difference.
    assert not (avoid(T,5)>=avoid(B,5))
    print("Direct positive and reversed-inequality negative controls passed.",flush=True)

def run():
    controls()
    parser=argparse.ArgumentParser();parser.add_argument('--section',choices=['short','five','small','middle','large']);s=parser.parse_args().section
    if s in (None,'short'):
        short.main(3);short.main(4)
    if s in (None,'five'):
        k,ps,idx,B,l=k5verify.main();k5verify.bernstein(k,idx,B,l)
    if s in (None,'small'):
        for k in range(6,9):finite.main(k)
    if s in (None,'middle'):
        for k in range(9,20):middle.main(k)
    if s in (None,'large'):large.main()
    print('All requested certificates passed.',flush=True)
if __name__=='__main__':run()
