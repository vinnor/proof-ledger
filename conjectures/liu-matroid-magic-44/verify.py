"""Exact finite controls for Liu et al., Conjecture 4.4 (Python 3.10+)."""
from itertools import product
from math import comb, prod
from fractions import Fraction as F
from functools import cache
from collections import Counter

cnt = Counter()


def require(test, message):
    if not test:
        raise ValueError(message)


def subs(mask):
    u = mask
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & mask


def bits(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length()-1
        mask ^= u


def union(seq):
    u = 0
    for a in seq:
        u |= a
    return u


def add(p, q, c=1, shift=0):
    r = list(p)+[0]*max(0, len(q)+shift-len(p))
    for i,t in enumerate(q):
        r[i+shift] += c*t
    return tuple(r)


def mul(p, q):
    r = ()
    for i,t in enumerate(q):
        r = add(r,p,t,i)
    return r


def value(p, x):
    return sum(c*x**i for i,c in enumerate(p))


def h(vec, d):
    # vec[t] is number of independent sets of size t.
    require(max(vec) == d, "wrong independent-set rank")
    return tuple(sum(vec[t]*(-1)**(i-t)*comb(d-t,i-t) for t in range(i+1))
                 for i in range(d+1))


@cache
def R(b):
    # product series exp(sum_{j>=2}(z+...+z^{j-1})x^j/j)
    if b < 0:
        return (1,)
    if b == 0:
        return (0,0)
    p = (0,)*(b+2)
    for j in range(2,b+2):
        p = add(p,mul((0,)+(1,)*(j-1),R(b-j)),F(1,b+1))
    # independent direct formula
    q = ()
    t = (0,1)
    for a in range(1,b+1):
        t = mul(t,(F(a,a+1),F(1-a,a+1)))
        q = add(q,t,comb(b-1,a-1),b-a)
    require(p == q and min(p) >= 0, "shifted positive factor mismatch")
    return p


def invert(E, A, r, check=None):
    # Inputs are bitmask ground set E, support sets A_i and rank lookup r.
    d = r[E]
    S = (1<<len(A))-1
    U = {J:union(A[i] for i in bits(J)) for J in subs(S)}
    C = {}
    out = ()
    for a in sorted(product(*(range(1,r[x]+1) for x in A)),key=sum,reverse=True):
        aa = {J:sum(a[i] for i in bits(J)) for J in U}
        if any(aa[J]>r[U[J]] for J in U):
            continue
        good = {T for T in subs(E)
                if all(r[T|U[J]] >= T.bit_count()+aa[J] for J in U)}
        if check:
            require(good == check(a), "wrong Hall equivalence")
        p = h(Counter(T.bit_count() for T in good),d-sum(a))
        for b,v in C.items():
            if all(j>=i for i,j in zip(a,b)):
                p = add(p,v,-prod(comb(j-1,i-1) for i,j in zip(a,b)),sum(b)-sum(a))
        require(min(p) >= 0, "negative inverse coefficient")
        C[a] = p
        cnt['inverse entries'] += len(p)
        for i in a:
            p = mul(p,R(i))
        out = add(out,p)
    return out


def compositions(n, budget):
    if not n:
        yield ()
    else:
        for a in range(budget+1):
            for rest in compositions(n-1,budget-a):
                yield (a,)+rest


def snap(flats, rank, weights=None, *, negative=False, expanded_only=False, no_common=False):
    # Direct calculation from dragon inequalities on arbitrary original indices.
    n = len(flats)
    weights = weights or [1]*n
    def data(fl):
        return [(list(bits(I)), rank(union(fl[i] for i in bits(I)))-1)
                for I in subs((1<<len(fl))-1) if I]
    D = data(flats)
    require(len(weights) == n and all(type(w) is int and w >= 1 for w in weights),
            "positive integral weights required")
    require(all(rank(x) >= 2 for x in flats), "rank below two")
    ground = union(flats)
    require(all(rank(v | (1 << i)) > rank(v)
                for v in flats for i in bits(ground ^ v)), "not a flat")
    filters = [{j for j, x in enumerate(flats) if x & v == x} for v in flats]
    demands = [rank(v)-1 for v in flats]
    seq = [k for k in compositions(n,D[0][1] if n else 0)
           if all(sum(k[i] for i in I)<=cap for I,cap in D)]
    squarefree = [{i for i,v in enumerate(k) if v}
                  for k in seq if all(v <= 1 for v in k)]
    local = all(any(J <= L and len(J) == need for J in squarefree)
                for L, need in zip(filters, demands))
    require(local == (not negative and not expanded_only),
            "original local coverage classification changed")
    if no_common:
        require(not any(all(len(K & L) == need for L, need in zip(filters, demands))
                        for K in squarefree), "common witness present")
        cnt["no common choice tested"] += 1
    d = max(map(sum,seq))
    chi = [sum(prod(comb(q*w+j-1,j) if j else 1 for j,w in zip(k,weights))
               for k in seq) for q in range(d+1)]
    # Triangular conversion via q/(1+q) at d+1 distinct points (Newton interpolation).
    pp, base = (), (1,)
    for i,u in enumerate(chi):
        z = F(i,i+1)
        pp = add(pp,base,(F(u,(i+1)**d)-value(pp,z))/value(base,z))
        base = mul(base,(-z,1))
    if negative:
        require(pp == (1, F(-7, 6), F(1, 3), 0), "lost simplex sign control")
        cnt["negative simplex"] += 1
        return
    require(min(pp) >= 0, "negative magic coefficient")
    fl = [v for v,w in zip(flats,weights) for _ in range(w)]
    E = (1<<len(fl))-1
    D = data(fl)
    inds = {T for T in subs(E)
            if all(sum((T>>i)&1 for i in I)<=cap for I,cap in D)}
    ranks = {}
    for T in range(E+1):
        ranks[T] = T.bit_count() if T in inds else max(ranks[T^(1<<i)] for i in bits(T))
    L = [sum(1<<j for j,x in enumerate(fl) if x&v==x) for v in fl]
    require(all(ranks[x] == rank(v)-1 for x,v in zip(L,fl)),
            "local condition failed after expansion")
    ans = h(Counter(T.bit_count() for T in inds),d)
    for S in inds-{0}:
        if 2*S.bit_count()>d:
            continue
        ss = list(bits(S))
        A = [L[i]&~S for i in ss]
        def check(a):
            extra = dict(zip(ss,a))
            return {T for T in subs(E^S)
                    if all(sum(extra.get(i,0)+(((S|T)>>i)&1) for i in I)<=cap
                           for I,cap in D)}
        r = {T:ranks[S|T]-len(ss) for T in subs(E^S)}
        ans = add(ans,invert(E^S,A,r,check))
    require(ans == pp, "magic transform and inversion disagree")
    cnt["expanded only" if expanded_only else "local positives"] += 1
    return pp


def vamos(x):
    # rank four sparse paving matroid; 4 labeled pairs, all pair-pair
    # unions except the last two pairs are circuit hyperplanes.
    return 3 if x in (15,51,195,60,204) else min(4,x.bit_count())


def fano(x):
    span = {0}
    for i in bits(x):
        span |= {a^(i+1) for a in span}
    return len(span).bit_length()-1


if __name__ == '__main__':
    for b in range(1,16):
        R(b)
    for m in range(3,7):
        # common full flat repeated exactly rank-minus-one times, possibly
        # supplied via weights, and full flat with proper subflats.
        full = (1<<m)-1
        snap([full]*(m-1),int.bit_count)
        snap([full],int.bit_count,[m-1],expanded_only=True)
        snap([(1<<i)-1 for i in range(2,m+1)],int.bit_count)
        snap([(1<<i)-1 for i in range(2,m+1)],int.bit_count,[2]+[1]*(m-2))
    # All four-element Boolean families with all pair sets and any triples.
    for X in range(16):
        snap([3,5,6,9,10,12]+[15^(1<<i) for i in bits(X)],int.bit_count)
    # Free matroids: empty list; repeated rank two; two no-common-K cases.
    snap([], int.bit_count)
    snap([3,3], int.bit_count, [2,3])
    require(snap([3,5,6,7], int.bit_count, no_common=True) ==
            (1, F(5,2), 3), "three-point magic vector")
    snap([3,5,6,9,10,12,15], int.bit_count, no_common=True)
    snap([7,25,42,52,127],fano)
    snap([3,12,48,192,255],vamos)
    snap([3,12,48,192,255],vamos,[1,2,1,1,2])
    snap([15],int.bit_count,negative=True) # no local spanning set
    for m,rank in [(7,fano),(8,vamos)]:
        E = (1<<m)-1
        r0 = {T:rank(T) for T in subs(E)}
        for r in [r0,{T:T.bit_count()+r0[E^T]-r0[E] for T in subs(E)}]:
            require(r[0] == 0 and all(
                0 <= r[T | (1 << i)] - r[T] <= 1
                for T in r for i in bits(E ^ T)), "rank increments")
            require(all(r[T | U] + r[T & U] <= r[T] + r[U]
                        for T in r for U in r), "rank submodularity")
            for mask in range(1,E+1):
                invert(E,[mask],r)
                invert(E,[mask,E],r)
                invert(E,[mask,E^mask],r)
                cnt['abstract families'] += 3
    expected = {"local positives": 35, "expanded only": 4, "no common choice tested": 2,
                "negative simplex": 1, "inverse entries": 20218, "abstract families": 2292}
    require(dict(cnt) == expected, "incomplete suite")
    print("Liu 4.4 exact finite controls:", dict(cnt))
