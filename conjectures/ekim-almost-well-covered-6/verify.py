#!/usr/bin/env python3
"""Exact supplementary controls for Ekim et al. Q1. Not a proof by enumeration.
Python 3.10+ standard library.
"""
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction

if not __debug__:
    raise RuntimeError("These controls require Python assertions enabled.")


def graph(n, edges):
    a = [set() for _ in range(n)]
    for v, w in edges:
        assert 0 <= v < n and 0 <= w < n and v != w and w not in a[v]
        a[v].add(w)
        a[w].add(v)
    return a

def girth_ok(a):
    for root in range(len(a)):
        seen = {root}
        layer = {root}
        # Repeated BFS predecessors give a triangle or 4-cycle;
        # an edge in layer two gives a cycle of length at most five.
        for _ in range(2):
            nxt = set()
            for v in layer:
                if a[v] & layer or (a[v] - seen) & nxt:
                    return False
                nxt.update(a[v] - seen)
            layer = nxt
            seen |= layer
        if any(a[v] & layer for v in layer):
            return False
    return True

def subsets(S, cap=None):
    return (set(t) for k in range(1 + (len(S) if cap is None else min(cap, len(S))))
            for t in combinations(S, k))

def induced_girth_ok(a):
    # A finite graph of minimum degree two or more contains a cycle.
    # Conversely the vertex set of a short cycle induces such a graph.
    return not any(all(len(a[v] & S) >= 2 for v in S)
                   for S in subsets(range(len(a)), 5) if len(S) >= 3)

def adj(a, S):
    return set().union(*(a[v] for v in S))

def brute(a):
    # Independent reference: masks and domination, no leaf preprocessing.
    n = len(a)
    masks = [sum(1 << w for w in row) for row in a]
    sizes = set()
    for I in range(1 << n):
        block, T = 0, I
        while T:
            b = T & -T
            block |= masks[b.bit_length()-1]
            if block & I:
                break
            T ^= b
        else:
            if (block | I) == (1 << n) - 1:
                sizes.add(I.bit_count())
    return max(sizes)-min(sizes)

def components(a, R):
    R = R.copy()
    while R:
        D = {R.pop()}
        while (new := adj(a, D) & R):
            D |= new
            R -= new
        yield D

def extrema(a, R):
    counts = [len(I) for I in subsets(R)
              if not I & (A := adj(a,I)) and R <= I | A]
    return max(counts), min(counts)

def projected(a, limit=2):
    R = {v for v, row in enumerate(a)
         if row and (len(row) > 1 or len(a[next(iter(row))]) > 1)}
    L = {v for v in R if len(a[v]) == 1}
    P = adj(a,L)
    H = R - L - P
    parts = list(components(a,H))
    # Instance maximum instead of enormous universal c: strengthens the
    # small-support certificate check, not a proposed polynomial cutoff.
    k = max([1]+list(map(len,parts)))
    alpha = sum(extrema(a,D)[0] for D in parts)
    score = 0
    for J in subsets(P,limit*k):
        blocked = adj(a,J)
        if J & blocked:
            continue
        loss = sum(len(a[v]&L)-1 for v in J)
        val = loss+alpha-sum(extrema(a,D-blocked)[1] for D in parts)
        score = max(score,val)
    return score

def check(a, expected=None):
    assert girth_ok(a)
    g = brute(a)
    if expected is not None:
        assert g == expected, (a,g,expected)
    for t in (1,2):
        score = projected(a,t)
        assert 0 <= score <= g and (score >= t) == (g >= t), (a,g,t,score)
    return g

def cycle(n, off=0):
    return [(off+i,off+(i+1)%n) for i in range(n)]

def branch_examples():
    # Three internally disjoint paths joining poles 0 and 1. The
    # representatives for the children of 0's neighbors are forced.
    for last, expected in [(3,2), (4,1)]:
        n = 2
        E = []
        for length in (3,3,last):
            path = [0] + list(range(n,n+length-1)) + [1]
            E.extend(zip(path,path[1:]))
            n += length-1
        a = graph(n,E)
        check(a,expected)
        reps = set()
        for u in a[0]:
            b, = a[u] - {0}
            z, = a[b] - {u}
            reps.add(z)
        if last == 3:
            assert reps == {1}
            survivors = set(range(n)) - reps - adj(a,reps)
            assert len(a[0] & survivors) == 3
            assert all(a[u] & survivors == {0} for u in a[0])
        else:
            assert len(reps) == 2 and 1 in reps and reps & adj(a,reps)

def graphs():
    counts = [0]*3
    for n in range(7):
        edges = list(combinations(range(n),2))
        for E in subsets(edges):
            a = graph(n,E)
            assert girth_ok(a) == induced_girth_ok(a), (n,E)
            if girth_ok(a):
                counts[min(2,check(a))] += 1
    # Labelled forests through order six plus 60 labelled six-cycles.
    assert sum(counts)==sum([1,1,2,7,38,291,2932+60])
    assert counts == [912, 1665, 755]
    for k in range(3,6):
        assert not girth_ok(graph(k,cycle(k)))
    check(graph(6,cycle(6)),1)
    check(graph(7,cycle(7)),0)
    check(graph(13,cycle(7)+cycle(6,7)),1)
    check(graph(12,cycle(6)+cycle(6,6)),2)
    check(graph(14,cycle(7)+cycle(7,7)),0)
    check(graph(8,cycle(7)+[(0,7)]),1)
    check(graph(9,cycle(7)+[(0,7),(0,8)]),2)
    check(graph(4,[(0,1),(0,2),(0,3)]),2) # two sizes, gap NOT one
    check(graph(6,[(0,1),(0,2),(0,3),(1,4),(1,5)]),1)
    # Four separate supports, no core: a certificate uses at most two.
    four_paths = graph(12,[(i,i+j) for i in range(0,12,3) for j in (1,2)])
    check(four_paths,4)
    assert projected(four_paths,1) == 1 and projected(four_paths,2) == 2
    # A C7 and a C6 with an isolated edge and a singleton.
    check(graph(16,cycle(7)+cycle(6,7)+[(13,14)]),1)
    # Common support touching a leaf in each of two core P4 components.
    E = [(j+i,j+i+1) for j in (0,4) for i in range(3)]
    E += [(8,0),(8,4),(8,9),(10,3),(10,11),(12,7),(12,13)]
    assert check(graph(14,E)) >= 2
    branch_examples()
    return counts

def occupancy():
    # Four targets, three independent trials; zero means no target hit.
    # Run all nonempty uniform outcome sets of sizes >=2 on this alphabet.
    opts = [tuple(T) for T in subsets(range(5)) if len(T)>=2]
    tested=0
    for trials in combinations_with_replacement(opts,3):
        hits=[set(x)-{0} for x in product(*trials)]
        N=len(hits)
        marginal={j:sum(j in H for H in hits) for j in range(1,5)}
        for S in subsets(range(1,5)):
            if len(S)<2:
                continue
            joint=sum(S<=H for H in hits)
            rhs=1
            for j in S:
                rhs*=marginal[j]
            assert joint*N**(len(S)-1)<=rhs
            tested+=1
        B=sum((Fraction(1,len(t)) for t in trials),Fraction())
        b=(B.numerator+B.denominator-1)//B.denominator
        assert all((N-x)*4**b>=N for x in marginal.values())
    # Relaxing the one-target rule makes the product bound false.
    hits=[set(),{1,2}]
    assert sum({1,2}<=H for H in hits)*2 > sum(1 in H for H in hits)*sum(2 in H for H in hits)
    assert tested == 36036
    return tested

if __name__=="__main__":
    print("labelled n<=6 by gap 0,1,>=2:",graphs())
    print("joint-hit checks:",occupancy())
    print("PASS: exact controls, not exhaustive proof of asymptotic lemmas")
