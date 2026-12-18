"""Supplementary finite checks only. Python 3.12+, stdlib, integer arithmetic."""
import sys
from itertools import combinations, product

def graph(n, edges):
    adj = [0]*n
    for a,b in edges:
        assert a != b and not (adj[a]>>b)&1
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    return tuple(adj)

def ok(adj, S):
    u = (1<<len(adj))-1
    for i in S:
        u &= ~(adj[i] | (1<<i))
    return all((adj[i]&u).bit_count()<=1 for i in range(len(adj)) if u>>i&1)

def cubics(n):
    # Exhaust all labeled simple cubic graphs, no connectivity assumption.
    a = [0]*n
    def go(i):
        if i == n:
            yield tuple(a)
            return
        k = 3-a[i].bit_count()
        for rest in combinations([j for j in range(i+1,n) if a[j].bit_count()<3],k):
            for j in rest:
                a[i] |= 1<<j
                a[j] |= 1<<i
            yield from go(i+1)
            for j in rest:
                a[i] ^= 1<<j
                a[j] ^= 1<<i
    yield from go(0)

def total_domination_controls():
    # C6: ordinary domination needs only two vertices, but total needs four.
    cycle = graph(6, [(i,(i+1)%6) for i in range(6)])
    def totally_dominates(g,S):
        mask = sum(1<<s for s in S)
        return all(a&mask for a in g)
    assert all((cycle[i] | (1<<i))&9 for i in range(6))
    assert not any(totally_dominates(cycle,S)
                   for S in combinations(range(6),3))
    assert totally_dominates(cycle,(0,1,3,4))

def small():
    counts = []
    for n in [4,6,8]:
        count = 0
        for g in cubics(n):
            assert any(ok(g,S) for S in combinations(range(n),n//4))
            count += 1
        counts.append(count)
    assert counts==[1,70,19355], counts
    assert not ok(graph(3,[(0,1),(1,2),(2,0)]),())
    # A cubic graph of order 8 whose bound cannot be decreased.
    cube = graph(8, [(i,i^b) for i in range(8) for b in [1,2,4] if i<(i^b)])
    assert not any(ok(cube,[i]) for i in range(8))
    return counts

def unit():
    # X,a,b,c,d,Y = 0,1,2,3,4,5.
    edges = [(0,1),(1,2),(1,3),(2,3),(2,4),(3,4),(4,5),(0,5)]
    def cut(x):
        return sum((x[i]^x[j]) for i,j in edges)
    for a,b in product(range(2),repeat=2):
        assert max(cut((a,*r,b)) for r in product(range(2),repeat=4))==6
    pair = edges + [(a+6,b+6) for a,b in edges]+[(5,6)]
    for exterior in ([(12,0),(13,11)],[(12,0),(12,11)],[(11,0)]):
        h = graph(14,pair+exterior)
        assert ok(h,[0,2,10]) and ok(h,[11,9,1])
        assert ok(h,[0,2,9,11])
        if len(exterior)==2:
            assert ok(h,[12,13,4,7])
    # Dropping an internal selection may fail.
    assert not ok(graph(14,pair+[(12,0),(13,11)]), [0,2])
    return 4

def partitions(n):
    if n==0:
        yield ()
        return
    for p in partitions(n-1):
        for i in range(max(p,default=-1)+2):
            yield p+(i,)

def subsets(X):
    X = sorted(X)
    for n in range(len(X)+1):
        for s in combinations(X,n):
            yield set(s)

def compress():
    # All contact equality patterns on 3 pairs, no triple intersection.
    patterns = 0
    constraints = 0
    for p in partitions(6):
        C = [set(p[i:i+2]) for i in (0,2,4)]
        if any(len(x)<2 for x in C) or set.intersection(*C):
            continue
        patterns += 1
        choices = [(i,j,3-i-j) for i,j in combinations(range(3),2) if C[i]&C[j]]
        for i,j,k in choices or [(0,1,2),(0,2,1),(1,2,0)]:
            common = C[i]&C[j]
            H = [C[i]|C[j], C[k]|common]
            assert sum(map(len,H))==6 and min(map(len,H))>=2
            for x in set(p):
                assert sum(x in y for y in C)==sum(x in y for y in H)
            # Every outside selection hitting the two lists hits at least two
            # original ports. Negative control: omitting one hit need not.
            for D in subsets(set(p)):
                if all(x&D for x in H):
                    assert sum(bool(x&D) for x in C)>=2
                    constraints+=1
            for D in subsets({0,1}):
                required = set().union(*(H[r] for r in D))
                ports = ({i,j} if 0 in D else set()) | ({k} if 1 in D else set())
                if D=={1} and common:
                    ports.add(i)
                assert required<=set().union(*(C[r] for r in ports))
                assert len(ports)+int(len(ports)<2)<=1+len(D)
                constraints+=1
    # A naive duplicate split would permit a single port to witness both lists.
    C = [{0,1},{2,3},{4,5}]
    bad = [{0,1,4},{2,3,5}]
    assert all(x&{4,5} for x in bad) and sum(bool(x&{4,5}) for x in C)==1
    return patterns,constraints

def seven():
    # All external selected/covered/uncovered patterns for unselected replacement.
    count = 0
    for state in product(range(3),repeat=3):  # 0 exposed,1 covered,2 selected
        hits = sum(x==2 for x in state)
        if hits==0 or (hits==1 and 0 in state):
            continue
        k = next((i for i in range(3) if state[i]!=2),0)
        missed = [i for i in range(3) if state[i]!=2 and i!=k]
        assert len(missed)<=1 and all(state[i]!=0 for i in missed)
        count+=1
    for D in subsets({0,1,2}):
        if not D:
            continue
        # t_i=i, p_i=i+3, w=6, external ends 7..9
        g = graph(10, [(0,1),(0,2),(1,2)]+[(i,i+3) for i in range(3)]
                  +[(i+3,6) for i in range(3)]+[(i+3,i+7) for i in range(3)])
        assert ok(g,[6]+[i+3 for i in D])
        count+=1
    return count

if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit("Use python3 -B verify.py without optimization or arguments")
    total_domination_controls()
    counts = unit(), seven(), compress(), small()
    assert counts == (4, 17, (51, 1671), [1, 70, 19355])
    print('unit boundary parities',counts[0])
    print('seven-block states',counts[1])
    print('port patterns, implications',counts[2])
    print('labeled cubic n=4,6,8',counts[3])
    print('PASS (finite controls only)')
