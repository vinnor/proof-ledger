"""Exact finite author controls; standard Python >=3.10. No network."""
from collections import Counter, deque
from functools import lru_cache
from itertools import product, permutations, combinations

def subset(mask): return frozenset(i for i in range(mask.bit_length()) if mask >> i & 1)
def bits(n): return [1 << i for i in range(n)]
def pairs(V,d): return {v: {v ^ b for b in bits(d) if v ^ b in V} for v in V}

def bfs_oracle(V,d):
    if not V: return False
    N = pairs(V,d)
    if any(len(z)>3 for z in N.values()): return False
    for v in V:
        dist={v:0}; q=deque([v])
        while q:
            u=q.popleft()
            for w in N[u]-dist.keys(): dist[w]=dist[u]+1;q.append(w)
        if len(dist)!=len(V) or any(s!=(v^w).bit_count() for w,s in dist.items()): return False
    return True

def pack(v,cols): return sum(1<<i for i,b in enumerate(cols) if v & b)

@lru_cache(None)
def maximal_empty(S,d):
    # Signed partial assignments, independently tested for maximality by deleting a literal.
    found=[]
    for pat in product((-1,0,1),repeat=d):
        fixed=sum(1<<i for i,x in enumerate(pat) if x!=-1)
        val=sum(1<<i for i,x in enumerate(pat) if x==1)
        if any((s&fixed)==val for s in S): continue
        if all(any(((s^val)&(fixed^b))==0 for s in S) for b in bits(d) if fixed&b):
            found.append((fixed,val))
    return tuple(found)

def header(A,B,d):
    # A,B on the remaining d coordinates. Return projected socket type, private
    # axes, and masks if the two policies can be chosen compatibly.
    T=A&B
    if not T: return None
    t=min(T)
    D=[];priv=[[],[]]
    for b in bits(d):
        if any((v^t)&b for v in T): D.append(b);continue
        owners=[i for i,X in enumerate((A,B)) if any((v^t)&b for v in X)]
        if len(owners)>1: return None
        for i in owners: priv[i].append(b)
    S=frozenset(pack(v,D) for v in T)
    proj=[{pack(v,D) for v in X} for X in (A,B)]
    palette=[]
    for fixed,val in maximal_empty(S,len(D)):
        occupied=[i for i,P in enumerate(proj) if any(v&fixed==val for v in P)]
        if len(occupied)>1: return None
        palette.append((fixed,val,occupied[0] if occupied else 0))
    return S,D,priv,palette

@lru_cache(None)
def parsed(V,d):
    if not V:return False
    if len(V)==1:return True
    h=1<<(d-1)
    A=frozenset(v for v in V if not v&h);B=frozenset(v^h for v in V if v&h)
    if not A or not B: return parsed(A or B,d-1)
    if not(parsed(A,d-1) and parsed(B,d-1)): return False
    if not header(A,B,d-1): return False
    for T in (A,B):
        if any(sum(s^b in T for b in bits(d-1))==3 for s in A&B): return False
    return True

def colored_control():
    checks=0
    for d in range(4):
        Q=range(1<<d)
        for m in range(1,1<<len(Q)):
            S=subset(m); E=maximal_empty(S,d)
            for colors in product((0,1),repeat=len(E)):
                W=[]
                for i in (0,1):
                    W.append({x for x in Q if all(c==i or x&f!=v for (f,v),c in zip(E,colors))})
                assert W[0]&W[1]==S
                for x,y in product(*W):
                    assert any((x^s)&(y^s)==0 for s in S)
                    checks+=1
    return checks

def terminal(V,d):
    # Directly test the shore rules on each cut/direction, distinct from counting
    # squares in the full graph. Reorder the varying axes after slicing.
    hits=[]
    for h in bits(d):
        old=[b for b in bits(d) if b!=h]
        A,B=(frozenset(pack(x,old) for x in V if bool(x&h)==side) for side in (False,True))
        if not A or not B: continue
        if not (parsed(A,d-1) and parsed(B,d-1)): continue
        cert=header(A,B,d-1)
        if not cert: continue
        T=A&B; S,D,priv,palette=cert
        N=pairs(S,len(D))
        if any(len(nei)>2 for nei in N.values()): continue
        todo=set(S); hascycle=False
        while todo:
            u=next(iter(todo)); comp={u};stack=[u]
            while stack:
                for w in N[stack.pop()]-comp:comp.add(w);stack.append(w)
            todo-=comp
            hascycle|=all(len(N[w])==2 for w in comp)
        if hascycle:continue
        M=[pairs(X,d-1) for X in (A,B)]
        if any(len(ns)!=3-(x in T) for G in M for x,ns in G.items()): continue
        for i,G in enumerate(M):
            for t in T:
                if len(N[pack(t,D)])!=1:continue
                u,v=G[t]
                if G[u]&G[v]=={t}: hits.append((h,i,t))
    return hits

def square_counts(V,d):
    return Counter(sum((v^a in V) and (v^b in V) and (v^a^b in V)
                       for a,b in combinations(bits(d),2)) for v in V)

def examples():
    # S4 permutations labelled by their inversions.
    s4=frozenset(sum(1<<i for i,(a,b) in enumerate(combinations(range(4),2))
                     if p.index(a)>p.index(b)) for p in permutations(range(4)))
    # Region signs of affine square sides + four symmetry axes, homogenized.
    # Sampling just defines a finite 40-word set; BFS independently certifies it.
    vals=set()
    for x,y,z in product(range(-6,7),repeat=3):
        signs=(x-z,x+z,y-z,y+z,x,y,x+y,x-y)
        if all(signs): vals.add(sum(1<<i for i,val in enumerate(signs) if val>0))
    assert len(vals)==40
    pos=[('permutahedron',s4,6),('nontransitive-40',frozenset(vals),8)]
    mid=frozenset(v for v in range(32) if v.bit_count() in (2,3))
    neg=[('Desargues',mid,5),('cube',frozenset(range(8)),3)]
    for k in range(3,8):
        path=[(1<<i)-1 for i in range(k+1)]
        C=set(path)|{x^path[-1] for x in path}
        neg.append(('prism-'+str(2*k),frozenset(C|{x|(1<<k) for x in C}),k+1))
    for label,V,d in pos+neg:
        assert bfs_oracle(V,d) and parsed(V,d)
        hits=terminal(V,d)
        assert bool(hits)==((label,V,d) in pos)
        print(label,'order',len(V),'square-count histogram',dict(sorted(square_counts(V,d).items())),'marked joins',len(hits))
    assert square_counts(frozenset(vals),8)=={1:32,0:8} # certifies nontransitivity

def substitution():
    # Genuine independent cross-product of two banks per shore with the same
    # colored interface (roots at 00,11). These four joins are open fragments.
    for le,ri in product((0,1),repeat=2):
        A={0,1,3}|({1|4} if le else set())
        B={0,2,3}|({2|8} if ri else set())
        assert header(A,B,4)
        V=frozenset(A|{x|16 for x in B})
        assert bfs_oracle(V,5) and parsed(V,5)
    # Occupied opposite sides of the same empty face: child shores isometric
    # with available slots, but join fails. All remaining axes are shared.
    # Find a mixed-face failure independently over all Q3 shores.
    small=[subset(m) for m in range(1,256) if parsed(subset(m),3)]
    for A,B in product(small,repeat=2):
        T=A&B
        if len(T)<2 or header(A,B,3) is not None: continue
        if any(sum(s^b in X for b in bits(3))>=3 for X in (A,B) for s in T):continue
        # Require every bit varying on T; this isolates face conflict, not
        # a private-axis failure.
        if not all(any((s^min(T))&b for s in T) for b in bits(3)):continue
        V=frozenset(A|{x|8 for x in B})
        assert not bfs_oracle(V,4)
        print('mixed-face negative:',sorted(A),sorted(B));return
    assert False,'missing negative control'

def main():
    print('colored-interface cross-pairs:',colored_control())
    for d in range(5):
        accepted=0
        for m in range(1,1<<(1<<d)):
            V=subset(m); ok=bfs_oracle(V,d)
            assert parsed(V,d)==ok,(d,m)
            accepted+=ok
        print('Q'+str(d),'subsets',(1<<(1<<d))-1,'accepted',accepted)
    substitution();examples()
    print('PASS')
if __name__=='__main__':main()
