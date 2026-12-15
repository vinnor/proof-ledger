#!/usr/bin/env python3
"""Independent finite controls for Q36. Stdlib only; arithmetic over Z, F2 and F3.
No search result is needed by the unrestricted written proof.
"""
from functools import cache
from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit('Run without -O; assertions must be enabled.')


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def subs(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1)&mask


def number(nodes):
    return sum(1 << i for i in nodes)


def incidence(nx, cols):
    """Neighborhood bitmasks for both sides."""
    return tuple(number(j for j, col in enumerate(cols, nx) if col>>x&1)
                 for x in range(nx)) + tuple(cols)


def bp_solver(nx, cols):
    """Partition into arbitrary bicliques or singletons by exact vertex-cover DP.
    For each X subset having a common neighbor try all nonempty Y subsets
    in its common neighborhood. Also permit deleting arbitrary vertices.
    """
    n = nx+len(cols)
    choices = [[1 << v] for v in range(n)]
    for xx in {xx for col in cols for xx in subs(col)}:
        common = number(j for j,col in enumerate(cols,nx) if col&xx == xx)
        for yy in subs(common):
            for v in bits(xx|yy):
                choices[v].append(xx|yy)

    @cache
    def f(vertices):
        if not vertices:
            return 0
        # Rarest available vertex, with a fixed tie break.
        v = min(bits(vertices), key=lambda i:len(choices[i]))
        return 1+min(f(vertices^part) for part in choices[v]
                     if part&vertices == part)
    return f


def connected(adj, mask):
    if not mask:
        return False
    seen = todo = mask & -mask
    while todo:
        nxt = 0
        for i in bits(todo):
            nxt |= adj[i]
        todo = nxt & mask & ~seen
        seen |= todo
    return seen == mask


def tree(n, edges):
    adj = [0]*n
    assert len(edges) == n-1
    for i,j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    assert connected(adj, (1<<n)-1)
    return adj


def reduced_traces(nx, host):
    """All connected incidence graphs on retained 0..nx-1 with min degree
    >=2 and incomparable rows and columns. Generate traces by actually
    enumerating connected vertex subsets of the untrimmed tree.
    """
    full = (1<<nx)-1
    traces = sorted({s&full for s in subs((1<<len(host))-1)
                     if (s&full).bit_count() >= 2 and connected(host,s)})
    compatible = [number(i for i,t in enumerate(traces) if s&t not in (s,t))
                  for s in traces]
    demands = [number(i for i,t in enumerate(traces) if t>>x&1 and not t>>z&1)
               for x in range(nx) for z in range(nx) if x!=z]

    def gen(chosen, options):
        # Meet a missing ordered separation demand by the first selected
        # available witness; exclude earlier alternatives to avoid duplicates.
        need = [d&options for d in demands if not chosen&d]
        if need:
            candidates = min(need, key=int.bit_count)
        else:
            cols = tuple(traces[i] for i in bits(chosen))
            adj = incidence(nx,cols)
            if min(s.bit_count() for s in adj)>=2 and connected(adj,(1<<len(adj))-1):
                yield cols
            candidates = options
        for i in bits(candidates):
            options ^= 1<<i
            yield from gen(chosen|1<<i, options&compatible[i])
    yield from gen(0,(1<<len(traces))-1)


def strip(m):
    # Label a,b,1,...,m,d,c as 0,1,...,m+3.
    return sorted([3,5,3<<(m+2),5<<(m+1)]
                  +[7<<i for i in range(1,m+1)])


def check_traces():
    for m in range(1,7):
        nx = m+4
        l,r = nx,nx+1
        spine = [l,*range(2,m+2),r]
        host = tree(nx+2,[(0,l),(1,l),(nx-2,r),(nx-1,r)]+list(zip(spine,spine[1:])))
        families = list(reduced_traces(nx, host))
        assert families and len(set(families))==len(families)
        dist = {}
        for cols in families:
            n = nx+len(cols)
            mask = (1<<n)-1
            f = bp_solver(nx,cols)
            b = f(mask)
            dist[b] = dist.get(b,0)+1
            if m==1:
                assert b<=3
            elif b>3:
                assert any(f(mask^(1<<v))>=b for v in range(n))
            if m>=2 and sorted(cols)==strip(m):
                assert b==3+m//2 and f(mask^4)==b
        if m>=2:
            assert tuple(strip(m)) in families
        expect = ({3:16}, {3:4,4:9}, {4:12,5:1}, {5:13}, {5:8,6:5}, {6:12,7:1})
        assert dist == expect[m-1]
        print('trunk',m,'reduced families',len(families),'bp counts',dist,flush=True)


def subdiv(adj):
    edges = [number((i,j)) for i,ns in enumerate(adj) for j in bits(ns) if i<j]
    return incidence(len(adj),edges)


def independent_faces(adj, k):
    def gen(mask, part, left):
        if not left:
            yield part
            return
        while mask.bit_count()>=left:
            x = mask & -mask
            mask ^= x
            yield from gen(mask & ~adj[x.bit_length()-1], part|x, left-1)
    return gen((1<<len(adj))-1, 0, k)


def betti(adj, d):
    """Direct reduced simplicial boundary ranks for positive degrees over F2."""
    assert d>=1
    def rank(k):
        pivots = {}
        rows = {s:i for i,s in enumerate(independent_faces(adj,k-1))}
        for s in independent_faces(adj,k):
            col = {rows[s^(1<<i)] for i in bits(s)}
            while col:
                p = max(col)
                if p not in pivots:
                    pivots[p]=col
                    break
                col ^= pivots[p]
        return len(pivots)
    return sum(1 for _ in independent_faces(adj,d+1))-rank(d+1)-rank(d+2)


def checks():
    # Positive and negative topology controls: 8-cycle has bp=3 but does
    # not beat n-bp. Also test the 10-cycle without and with a common core.
    for leaves,core in [(4,0),(4,1),(5,0),(5,1),(5,2),(5,3)]:
        nx = leaves+core
        n = nx+leaves
        extra = number(range(leaves,nx))
        cols = [extra|number((i,(i+1)%leaves)) for i in range(leaves)]
        if core:
            host = tree(nx,[(i,leaves) for i in range(leaves)]
                        +[(i,i+1) for i in range(leaves,nx-1)])
            assert all(connected(host,col) for col in cols)
            assert not connected(host,cols[0] ^ (1<<leaves))
        adj = incidence(nx,cols)
        b = bp_solver(nx,cols)((1<<n)-1)
        h = betti(adj,2)
        assert b==leaves-1 and h==1
        if core<=1:
            # Compute on the entire subdivision, not via Alexander duality.
            top = betti(subdiv(adj),n-4)
            assert top==1
            # This is the degree of one witness, not an upper bound.
            assert (n-3 > n-b) == (leaves == 5)
        else:
            top = 'not tested'
        opened = cols.copy()
        opened[0] ^= 1  # remove an edge between marked vertices
        assert betti(incidence(nx,opened),2) == (leaves == 4)
        print('cycle',2*leaves,'core',core,'bp',b,'H2',h,'subdivision H(n-4)',top,flush=True)
    # A singleton column is legal; two unused X points count as two parts.
    assert bp_solver(3,[1])(15)==3
    assert bp_solver(3,[1,0])(31)==4
    # A pure complete bipartite graph has no positive independence homology.
    assert betti(incidence(3,[7]*3),2)==0


def ternary_rank(faces):
    """Rank of augmented simplicial boundary over F3 with signed columns.

    Rows are simplex bitmasks, including the empty face in degree -1.
    Pivots are normalized to coefficient one.
    """
    basis = {}
    for face in faces:
        col = {face ^ (1 << v): 1 + (i % 2)
               for i, v in enumerate(bits(face))}
        while col:
            lead = max(col)
            scale = col[lead]
            if lead not in basis:
                # Each nonzero scalar is its own inverse in F3.
                basis[lead] = {i: a*scale % 3 for i, a in col.items()}
                break
            for i, a in basis[lead].items():
                z = (col.get(i, 0) - scale*a) % 3
                if z:
                    col[i] = z
                else:
                    col.pop(i, None)
    return len(basis)


def all_small_inputs():
    """Every labelled 2-by-3 input and every induced subdivision witness.

    Take the 1-subdivision of K_(2,3) in a fixed edge order. Deleting
    subdivision points alone realizes all 64 graph subdivisions. Also
    allow arbitrary old-vertex deletions during the regularity search.
    """
    edges = [number((i, j)) for i, j in product(range(2), range(2, 5))]
    adj = incidence(5, edges)
    seen = Counter()

    @cache
    def index(mask):
        if not mask:
            return 0  # empty face is the augmented degree -1 witness
        groups = [[] for _ in range(mask.bit_count()+2)]
        for s in subs(mask):
            if all(not (adj[v] & s) for v in bits(s)):
                groups[s.bit_count()].append(s)
        ranks = [ternary_rank(g) for g in groups]
        h = [len(groups[k])-ranks[k]-ranks[k+1]
             for k in range(1, len(groups)-1)]
        assert min(h) >= 0
        return max((k for k, dim in enumerate(h, 1) if dim), default=0)

    # In S(K_2) itself the two old endpoints and the new point form P3.
    assert index(edges[0] | (1 << 5)) == 1
    for sel in range(64):
        cols = [0, 0, 0]
        for i in bits(sel):
            cols[i % 3] |= 1 << (i // 3)
        r = max(index(s) for s in subs(31 | (sel << 5)))
        # Omitting mask 0 cannot change a nonnegative maximum.
        b = bp_solver(2, cols)(31)
        assert r == 5-b
        seen[r] += 1
    assert seen == {0: 1, 1: 6, 2: 27, 3: 29, 4: 1}
    assert index.cache_info().currsize == 2047
    print("2 by 3: 64 labelled inputs, 2047 nonempty induced masks; F3:", dict(seen))


if __name__ == '__main__':
    all_small_inputs()
    checks()
    check_traces()
    print('PASS: all finite checks; no field-independent inference from ranks')
