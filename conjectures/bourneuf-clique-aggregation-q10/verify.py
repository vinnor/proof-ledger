#!/usr/bin/env python3
"""Exact finite controls for clique-aggregation Q10; no proof by experiment.
The recursion's deliberately enormous parameter constants would make end-to-end
tests on tiny graphs vacuous. Test the actual structural/inequality steps instead.
"""
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run verify.py without -O: the exact checks require assertions.")

def partitions(n):
    def rec(i, blocks):
        if i == n:
            yield tuple(tuple(b) for b in blocks)
        else:
            for j in range(len(blocks)):
                blocks[j].append(i)
                yield from rec(i + 1, blocks)
                blocks[j].pop()
            blocks.append([i])
            yield from rec(i + 1, blocks)
            blocks.pop()
    yield from rec(0, [])

def subsets(xs):
    for r in range(len(xs) + 1):
        yield from combinations(xs, r)

def check_graphs():
    n = 4
    pairs = list(combinations(range(n), 2))
    checks = 0
    violated_if_red_ignored = 0
    for E in map(set, subsets(pairs)):
        def has(x, y):
            return tuple(sorted((x, y))) in E
        cliques = [S for S in subsets(range(n)) if all(has(x, y) for x,y in combinations(S, 2))]
        for p in partitions(n):
            J = range(len(p))
            def col(i, j):
                a = [has(x,y) for x in p[i] for y in p[j]]
                return 2 if all(a) else 1 if any(a) else 0
            d = max(sum(col(i,j)==1 for j in J if i!=j) for i in J)
            P = max(map(len, p))
            pool = []
            for A in subsets(J):
                if any(col(i,j)==0 for i,j in combinations(A, 2)):
                    continue
                U = {v for i in A for v in p[i]}
                pool.append(U)
                for v in U:
                    miss = sum(not has(v,w) for w in U if w != v)
                    assert miss <= (d+1)*P-1
                    violated_if_red_ignored += int(miss > P-1)
                checks += 1
            for K in cliques:
                assert any(set(K) <= U for U in pool)
    assert violated_if_red_ignored > 0
    return checks

def check_trigraphs():
    n = 4
    pairs = list(combinations(range(n), 2))
    count = 0
    disconnected = False
    for labels in product(range(3), repeat=len(pairs)):
        col = dict(zip(pairs,labels)) # white=0, red=1, black=2
        d = max(sum(col[tuple(sorted((v,w)))]==1 for w in range(n) if w != v) for v in range(n))
        for S in subsets(range(n)):
            if any(col[p] == 0 for p in combinations(S, 2)):
                continue
            omega = max(len(A) for A in subsets(S) if all(col[p]==2 for p in combinations(A,2)))
            unseen = set(S)
            roots = []
            while unseen:
                r = min(unseen)
                roots.append(r)
                queue = [r]
                unseen.remove(r)
                while queue:
                    v = queue.pop()
                    for w in list(unseen):
                        if col[tuple(sorted((v,w)))] == 1:
                            queue.append(w)
                            unseen.remove(w)
            assert len(roots) <= omega
            assert len(S) <= (d+1)*omega
            disconnected |= len(roots) > 1
            count += 1
    assert disconnected
    return count

def check_padding():
    tested = hurt = 0
    for q in range(2,22):
        for h in range(1,20):
            t = q*h
            miss = q*comb(h,2) # attain with independent blocks
            assert q*miss <= comb(t,2)
            for s in range(h+1): # s = new vertices not previously present
                w = t+s
                worst = miss + comb(w,2)-comb(t,2)
                assert q*worst <= 3*comb(w,2)
                hurt += int(q*worst > comb(w,2))
                tested += 1
    assert hurt > 0
    return tested

if __name__ == "__main__":
    print("PASS: graph/partition supports", check_graphs())
    print("PASS: trigraph supports", check_trigraphs())
    print("PASS: equal-block padding controls", check_padding())
