"""Exhaustive finite illustration, not used as proof. Python 3.12+, standard library."""
from itertools import combinations, product
from collections import Counter

def profiles(n, edges):
    sets=[[] for _ in range(n)]
    for (u,v),c in edges.items():
        sets[u].append(c)
        sets[v].append(c)
    gaps=[]
    for colors in sets:
        z=sorted(colors)
        assert len(set(z))==len(z), "improper coloring"
        gaps.append([(b-a-1,a) for a,b in zip(z,z[1:])])
    return gaps

def repair(n,edges):
    gaps=profiles(n,edges)
    D=sum(h for gs in gaps for h,a in gs)
    t=(D+1)//2
    bad=[(x,h,a) for x,gs in enumerate(gaps) for h,a in gs if h>t]
    if not bad:
        return 0
    (v,g,a),=bad
    b=a+g-t
    before=dict(edges)
    last=None
    cur=v
    path=[]
    while True:
        opt=[(e,c) for e,c in before.items() if cur in e and e!=last and c in (a,b)]
        if not opt: break
        (e,c),=opt
        assert e not in path
        path.append(e)
        last=e
        cur=sum(e)-cur
    after=dict(before)
    for e in path:
        after[e]=a+b-before[e]
    out=profiles(n,after)
    assert all(h<=t for gs in out for h,_ in gs)
    return len(path)

def main():
    assert repair(4,{(0,1):1,(1,2):2,(0,3):5})==2
    try:
        profiles(4,{(0,1):2,(1,2):2,(0,3):5})
    except AssertionError:
        pass
    else:
        raise AssertionError("single-edge recolor control did not fail")
    x=Counter()
    pairs=list(combinations(range(4),2))
    for cs in product(range(6), repeat=len(pairs)):
        edges={e:c for e,c in zip(pairs,cs) if c} # zero = absent
        if any(len(z)!=len(set(z)) for v in range(4)
               for z in [[c for e,c in edges.items() if v in e]]): continue
        x[repair(4,edges)]+=1
    assert x[0] and x[1] and x[2]
    assert (6+1)//2 < 4
    print("All proper partial five-colorings of K4:",sum(x.values()))
    print("Recoloring path lengths:",sorted(x.items()))

if __name__=="__main__":
    main()
