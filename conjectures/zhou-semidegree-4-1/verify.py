"""Exact finite controls for the semidegree formula.
Run Python 3.12 without -O to keep assertions active. No full enumeration.
"""
from itertools import permutations, product, combinations


def bound(k, ell):
    assert k >= 2 and ell >= 0
    m, b = k+ell, ell+3*k
    B = 2*b*(2*b+ell+1) + 4*k
    M = B + 2*k*(k+1)*(B*B-1)
    L = (1+b)*M + 5*k
    H = 1000*m*m*L
    J = (H-1).bit_length()
    N, t = H*J*J, (20*m*J)**2
    assert J >= 4 and N <= 1 << (2*J)
    assert N >= (2*t+ell+1)*L and t+1 >= ell+2*k-1
    assert t > (1+ell)**2  # use sqrt(2)<3/2 in the union bound
    return N


def cuts(n,E):
    return [tuple(i for i,(a,b) in enumerate(E) if X>>a&1 and not X>>b&1)
            for X in range(1,(1<<n)-1)]


def count(n,E,k,C,independent=False):
    def reach(f,i,rev):
        r = {0}
        while True:
            old = len(r)
            for j,(a,b) in enumerate(E):
                if rev:
                    a,b = b,a
                if f[j] == i and a in r:
                    r.add(b)
            if len(r) == old:
                return old == n

    def good(f):
        if independent:
            return all(reach(f,i,r) for i in range(k) for r in (0,1))
        return all(len({f[j] for j in c}) == k for c in C)
    return sum(good(f) for f in product(range(k),repeat=len(E)))


def truncated(k,ell,stop):
    answer = failures = 0
    for n in range(k+1,stop):
        arcs = list(permutations(range(n),2))
        for mask in range(1<<len(arcs)):
            E = [e for j,e in enumerate(arcs) if mask>>j&1]
            if len(E) < n*k:
                continue
            if any(sum((x,y) not in E and (y,x) not in E
                       for y in range(n) if x != y) > ell for x in range(n)):
                continue
            C = cuts(n,E)
            if min(map(len,C)) < k:
                continue
            p = count(n,E,k,C)
            if n <= 4:
                assert p == count(n,E,k,C,True)
            if not p:
                sigma = min(sum(e[r] == v for e in E)
                            for v in range(n) for r in (0,1))
                answer = max(answer,1+sigma)
                failures += 1
    return answer,failures


def exact_d(k,ell):
    """Specification; computationally infeasible for the full bound."""
    return truncated(k,ell,bound(k,ell))[0]


def ports(q):
    # Complete seven-vertex blocks; unmarked v with forced two-step routes.
    X,Y,v = range(7),range(7,14),14
    G = list(permutations(X,2))+list(permutations(Y,2))+list(product(Y,X))
    G += [(i,i+7) for i in range(q)]
    D = G + [(x,v) for x in X]+[(v,y) for y in Y]
    assert all(sum(a==x for a,b in D)>6 for x in X)
    assert all(sum(b==y for a,b in D)>6 for y in Y)
    assert min(map(len,cuts(15,D))) >= 2 and min(map(len,cuts(14,G))) == q
    for side,E in [(X,G),(Y,[(b,a) for a,b in G])]:
        R = [set(s) for j in range(1,8) for s in combinations(side,j)]
        c = [sum(a in s and b not in s for a,b in E) for s in R]
        size = next(j for j in range(8) for I in combinations(side,j)
                    if all(d+len(s.intersection(I))>=2 for s,d in zip(R,c)))
        assert size == 2-q


def main():
    for k in range(2,32):
        for ell in range(40):
            bound(k,ell)
    K3 = list(permutations(range(3),2))
    S4 = [(i,(i+j)%4) for i in range(4) for j in (1,2)]
    assert count(3,K3,2,cuts(3,K3)) == 2
    assert min(map(len,cuts(4,S4))) == 2 and count(4,S4,2,cuts(4,S4)) == 0
    assert truncated(2,0,4) == (0,0)
    v = truncated(2,0,5)
    print("n<=4, k=2, ell=0: truncated d, labelled failures",v)
    assert v == (3,6)
    print("N(2,0) =",bound(2,0),"(not enumerated)")
    ports(0)
    ports(1)
    # All length-eight neighbourhood words for k=2, ell=1, no margin restriction.
    worst = 0
    for w in product(range(4),repeat=8):
        if w.count(0)>1:
            continue
        bad = sum(sum(c&1 for c in w[:j])<2 and
                  sum(c>>1 for c in w[j+2:])<2 for j in range(7))
        worst = max(worst,bad)
    assert worst == 6
    print("Passed cut/reach checks, deletion ports, moving threshold and constants.")


if __name__ == "__main__":
    main()
