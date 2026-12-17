"""Integer-only controls for Romero's adjacent-edge model, standard library Python.
Run without -O. No finite test is needed as an assumption of the proof.
"""
import sys
from itertools import combinations
from math import comb, prod
from collections import Counter


def edge(i, j):
    assert i != j
    return (min(i, j), max(i, j))


def cycle(n, b=1):
    assert 2*b < n
    return {edge(i, (i+t) % n) for i in range(n) for t in range(1, b+1)}


def far(n, t):
    j = n//2
    if n % 2:
        return {edge(2*i*j % n, (2*i+1)*j % n) for i in range(t)}
    return {edge(i, i+j) for i in range(t)}


def cubic(n):
    j = n//2
    return cycle(n) | {edge(i, i+j) for i in range(j+n%2)}


def witness(n, m):
    k, r = divmod(2*m, n)
    s = n-r
    h = (k+1)//2
    if k == 1:
        return {(i,i+1) for i in range(n-1)}
    if k % 2 == 0:
        return cycle(n,h) | far(n,r//2)
    if k == 3:
        if r <= 4:
            E = cubic(n)
            d = degrees(n,E)
            F = set(combinations([i for i in range(n) if d[i]==3],2)) - E
            for _ in range(r//2):
                a = min(F)
                E.add(a)
                F = {p for p in F if not set(p).intersection(a)}
            return E
        if s == 2:
            return cycle(n,2) - {(0,1)}
        E = cubic(s) - {(0,1),(2,3)}
        D = cycle(r,2) - {(0,1),(2,3)}
        return E | {(i+s,j+s) for i,j in D} | {(i,i+s) for i in range(4)}
    if r < h:
        E = cycle(n,h-1)
        if n%2:
            return E | (cycle(n,n//2) - cycle(n,n//2-1) - far(n,s//2))
        return E | far(n,n//2) | {(i,i+h) for i in range(r//2)}
    E = cycle(n,h)
    t, l = divmod(s//2,h)
    for a in range(t+1):
        for i in range(h if a<t else l):
            x = 2*h*a+i
            E.remove((x,x+h))
    return E


def degrees(n,E):
    d = [0]*n
    for i,j in E:
        assert 0 <= i < j < n
        d[i]+=1
        d[j]+=1
    return d


def connected(n,E,absent=()):
    mask = (1<<n)-1-sum(1<<i for i in absent)
    A = [0]*n
    for i,j in E:
        A[i] |= 1<<j
        A[j] |= 1<<i
    todo = mask & -mask
    while todo:
        bit = todo & -todo
        mask ^= bit
        todo = ((todo ^ bit) | A[bit.bit_length()-1]) & mask
    return not mask


def shocks(E):
    return [(e,f) for e,f in combinations(E,2) if set(e).intersection(f)]


def direct(n,E,h, *, disjoint_only=False):
    # No star formulas: union overlapping shocks and test actual connectivity.
    hits = 0
    F = shocks(E)
    for j in range(1,h+1):
        for S in combinations(F,j):
            if disjoint_only and len({e for pair in S for e in pair}) != 2*j:
                continue
            if not connected(n, E.difference(*S)):
                hits += 1
        if hits:
            return j,hits
    return h+1,0


def prediction(n,E):
    k, r = divmod(2*len(E),n)
    s = n-r
    h = (k+1)//2
    d = degrees(n,E)
    assert sorted(d)==[k]*s+[k+1]*r
    b = sum(d[i]!=d[j] for i,j in E)
    if k == 1:
        B = n-2
    elif k%2 == 0:
        B = prod(range(1,k,2))*s
    elif k == 3:
        assert b <= 8 or r <= 4
        B = (21*s+6*r+b)//2
    else:
        assert 2*b < k*(3*k-7)
        B = prod(range(1,k,2))*(3*k*(k-1)*s//2+k*r+b)
    return h,B


def obstruction_check():
    # The triangular prism: its three-edge matching cut cannot be covered by two shocks.
    prism = {(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5)}
    assert direct(6,prism,2) == (2,63)
    K6 = set(combinations(range(6),2))
    assert direct(6,K6,3) == (3,540)
    assert direct(6,K6,3,disjoint_only=True) == (3,360)
    # Negative controls: omitting the repeated-edge option at degree 3
    # or omitting the cubic-edge term gives a wrong count.
    assert direct(6,prism,2,disjoint_only=True) == (2,45)
    assert 63 != 9*6
    # Two K4's each with one edge removed, joined across the gaps
    # by two disjoint edges. Cubic but not 3-connected; stars and
    # adjacent cubic pairs alone no longer suffice.
    G = set(combinations(range(4),2)) - {(0,1)}
    H = G | {(i+4,j+4) for i,j in G} | {(0,4),(1,5)}
    j,C = direct(8,H,2)
    assert (j,C)==(2,120) and C>9*8+12
    assert not connected(8,H,(0,1))

    # k=3, r=4, t=1. The crude estimate allows a tie at 62.
    T = {(0,1),(0,2),(1,2),(3,5),(3,4),(4,7),(6,7),
         (0,3),(0,4),(0,5),(1,5),(1,6),(2,6),(2,7)}
    assert sorted(degrees(8,T)) == [3]*5+[4]*2+[5]
    assert direct(8,T,2) == (2,65)


def main():
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit("Use python3 -B verify.py without optimization or arguments")
    obstruction_check()
    cases = vertices = exact = 0
    for n in range(3,43):
        for m in range(n-1,comb(n,2)+1):
            E = witness(n,m)
            assert len(E)==m and connected(n,E)
            h,B = prediction(n,E)
            k = 2*m//n
            if k >= 4:
                assert cycle(n,k//2) <= E
            if n<=12 or (k==3 and n<=24):
                if k>=2:
                    for X in combinations(range(n),h):
                        assert connected(n,E,X)
                        vertices+=1
            if n<=9 and (h<=2 or (n<=7 and h==3)):
                assert direct(n,E,h) == (h,B)
                exact+=1
            cases+=1
    assert (cases,vertices,exact)==(11520,55286,68)
    print('competitors',cases,'vertex deletion tests',vertices,'direct counts',exact)
    total = gaps = 0
    counts = Counter()
    for n in range(3,7):
        pairs = list(combinations(range(n),2))
        for m in range(n-1,len(pairs)+1):
            H = witness(n,m)
            h,B = prediction(n,H)
            for T in combinations(pairs,m):
                E = set(T)
                if not connected(n,E):
                    continue
                total+=1
                d = degrees(n,E)
                if max(d)-min(d)<=1:
                    continue
                gaps+=1
                j,C = direct(n,E,h)
                assert j<h or j==h and C>B, (n,m,E,j,C,h,B)
                counts['earlier' if j<h else 'more']+=1
    assert total==4+38+728+26704
    assert gaps==24329 and counts=={'earlier':8055,'more':16274}
    print('labelled connected graphs',total,'unbalanced',gaps,dict(counts))


if __name__ == '__main__':
    main()
