"""Exact finite checks for the written annulus odd-crossing proof.
Python 3.12, standard library. The geometric and all-input proof is in paper.tex.
"""
from itertools import product, combinations, permutations
from math import comb


def check(test):
    if not test:
        raise ValueError("certificate check failed")


def cost(inner, outer, signs, sizes):
    # Each identifier denotes a run with identical internal order/spin.
    n = len(inner)
    check(n == len(set(inner)) == len(outer) == len(signs) == len(sizes))
    check(set(inner) == set(outer) == set(signs) == set(sizes))
    pos = {x: i for i, x in enumerate(outer)}
    return sum(sizes[x] * sizes[y] for x, y in combinations(inner, 2)
               if (pos[x] > pos[y]) != (signs[x] != signs[y]))


def local_test():
    t = 2
    outer = "llABCrr"  # distinct representatives 0,1, then A,B,C, then 5,6
    n = len(outer)
    sizes = [1, 1, 2*t, t, 2*t, 1, 1]
    count = 0
    for a,b,c,d in product((-1, 1), repeat=4):
        spins = [a,b,1,-1,1,c,d]
        good = (a == b == -c == -d)
        opt = 10**9
        for order in permutations(range(n)):
            charge = sum(sizes[i]*sizes[j] for i,j in combinations(order,2)
                         if (i in (2,3,4) or j in (2,3,4))
                         and (i>j) != (spins[i]!=spins[j]))
            opt = min(opt, charge)
            count += 1
        check(opt == 2*t*t if good else opt >= 2*t*t + t)
    return count


def instance(n, edges, x, broken=False):
    m = len(edges)
    S = 4*m
    t = 2*(S*S+1)
    R = 8*n*t+S
    p = R+1
    D = 6*p+R
    W = 5*D+1
    check(t > comb(S, 2) and 2*p > R-1 and W > 4*D)
    lengths = {c:W for c in ("LL","LR","RL","RR")}
    lengths.update({"X1":p,"Z2":2*p,"X3":2*p,"Z4":p})
    signs = dict.fromkeys(lengths,1)
    left, right = [], []
    for e,(i,j) in enumerate(edges):
        check(i < j)
        left.extend([("l",j,e), ("l",i,e)])
    for e in reversed(range(m)):
        i,j = edges[e]
        for v in ((i,j) if broken else (j,i)):
            right.append(("r",v,e))
    for side, i, e in left+right:
        lengths[side,i,e] = 1
        signs[side,i,e] = x[i] if side=="l" else -x[i]
    rows, Aband, Bband, Cband = [], [], [], []
    for i in range(n):
        a,b,c,u,v = [(kind,i) for kind in "ABCuv"]
        lengths.update({a:2*t, b:t, c:2*t, u:3*t//2, v:3*t//2})
        signs.update({a:1, b:-1, c:1, u:-1, v:-1})
        L = [q for q in left if q[1]==i]
        Rr = [q for q in right if q[1]==i]
        fan = [b]+Rr+L+[a,c] if x[i]==1 else [a,c]+Rr+L+[b]
        rows.extend([u]+fan+[v])
        Aband.append(a)
        Bband.extend([u,b,v])
        Cband.append(c)
    inner = ["LL","X1","X3","LR"]+rows+["RL","Z2","Z4","RR"]
    outer = (["LL","RL"]+left+["X1"]+Aband+["Z2"]+Bband+["X3"]
             +Cband+["Z4"]+right+["LR","RR"])
    check(sum(lengths.values()) == 4*W+D)
    return inner,outer,signs,lengths


def fields_and_corners():
    n=4
    E=[(0,1),(0,2),(1,3),(2,3)]
    inner,outer,signs,w = instance(n,E,(1,-1,1,-1))
    corners=["LL","LR","RL","RR"]
    controls=["X1","X3","Z2","Z4"]
    W, p = w["LL"],w["X1"]
    for z in product((-1,1),repeat=4):
        v=cost(corners,["LL","RL","LR","RR"],dict(zip(corners,z)),dict.fromkeys(corners,W))
        check(v == W*W if len(set(z))==1 else v >= 2*W*W)
    def f(e, pool):
        return sum(w[u]*signs[u]*(1 if (inner.index(e)<inner.index(u)) ==
                                   (outer.index(e)<outer.index(u)) else -1)
                   for u in pool)
    for e in controls:
        check(f(e,corners)==2*W)
    for e in inner:
        if isinstance(e, str):
            continue
        check(f(e,corners)==0)
        if len(e)==2:
            check(f(e,controls)==2*p*signs[e])
        else:
            check(f(e,controls)==0)
            fixed=[q for q in inner if isinstance(q,str) or
                   (len(q)==2 and (q[1]!=e[1] or q[0] in "uv"))]
            check(f(e,fixed)==0)


def unit_replay(data):
    # Fenwick count on actual unit port ranks of each spin (no weighted arithmetic).
    inner,outer,signs,sizes = data
    ranks={}
    size=0
    for key in outer:
        ranks[key]=range(size+1,size+sizes[key]+1)
        size+=sizes[key]
    tree={s:[0]*(size+1) for s in (-1,1)}
    seen={s:0 for s in tree}
    def prefix(spin, j):
        ans=0
        while j:
            ans+=tree[spin][j]
            j-=j & -j
        return ans
    total=0
    for key in inner:
        s=signs[key]
        for j in ranks[key]:
            total+=seen[s]-prefix(s,j)+prefix(-s,j)
            seen[s]+=1
            while j<=size:
                tree[s][j]+=1
                j+=j & -j
    check(total==cost(*data))
    return total,size


def all_cuts():
    ng=nc=0
    for n in (2,3,4):
        pairs=list(combinations(range(n),2))
        for mask in range(1,1<<len(pairs)):
            E=[e for k,e in enumerate(pairs) if (mask>>k)&1]
            if len(set().union(*map(set,E)))<n:
                continue
            ng+=1
            base=cost(*instance(n,E,(1,)*n))
            for x in product((-1,1),repeat=n):
                val=cost(*instance(n,E,x))
                cut=sum(x[i]!=x[j] for i,j in E)
                check(val==base-2*cut)
                nc+=1
    return ng,nc



def parity_controls():
    # Four distinct rational inner and outer port positions, using a
    # common denominator. For each pair explicitly count integral translates
    # whose line segments cross strictly inside the strip.
    n, den = 4, 11
    tests = 0
    for top in permutations((1, 3, 5, 7)):
        for shift in product(range(-2, 3), repeat=n):
            for e, f in combinations(range(n), 2):
                below = 2*(e-f)
                above = top[e]-top[f]+den*(shift[e]-shift[f])
                count = sum((below-den*k)*(above-den*k) < 0
                            for k in range(-6, 7))
                expected = ((e < f) != (top[e] < top[f])) ^ bool(
                    (shift[e]-shift[f]) % 2)
                check(count % 2 == expected)
                tests += 1
    check(tests == 90000)
    print("Exact strip pair parity controls:", tests)


def main():
    parity_controls()
    fields_and_corners()
    print("local representative orders + spins:",local_test())
    print("graphs without isolates (2..4), coherent assignments:",all_cuts())
    a,b=(1,1),(1,-1)
    u,N=unit_replay(instance(2,[(0,1)],a))
    v,_=unit_replay(instance(2,[(0,1)],b))
    check(u-v==2)
    print("unit replay: edges, same, different:",N,u,v)
    # Undo the prescribed within-edge inversion. All cut information disappears.
    x=cost(*instance(2,[(0,1)],a,broken=True))
    y=cost(*instance(2,[(0,1)],b,broken=True))
    check(x==y and x==u-1)
    print("negative control: broken mirror gives",x,y)
    print("PASS")


if __name__=="__main__":
    main()
