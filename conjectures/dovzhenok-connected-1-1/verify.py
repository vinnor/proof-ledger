"""Finite checks of coding and copy counts, not a proof of the growth arguments."""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod


if not __debug__:
    raise RuntimeError("Run without -O")


def edge(a,b):
    return tuple(sorted((a,b)))


def graph_controls():
    checked = paths = chords = exceptions = 0
    for r in (3,4):
        roles = list(range(r))
        pairs = list(combinations(roles,2))
        for mask in range(1<<len(pairs)):
            E = [e for j,e in enumerate(pairs) if mask>>j&1]
            S = {0}
            for _ in roles:
                S.update(y for x in roles for y in roles if x in S and edge(x,y) in E)
            if len(S)<r:
                continue
            checked += 1
            no_path = []
            for i in roles:
                candidates = [(j,h) for j,h in permutations(roles,2)
                              if i!=h and edge(i,j) in E and edge(j,h) in E]
                if not candidates:
                    no_path.append(i)
                for j,h in candidates:
                    paths += 1
                    chords += edge(i,h) in E
            assert bool(no_path)==(len(E)==r-1 and
                    any(sum(i in e for e in E)==r-1 for i in roles))
            exceptions += len(no_path)
            if no_path:
                continue
            # Independently search for the edge-loss monomial witness.
            K = r*len(E)+1
            widths = {e:i+1 for i,e in enumerate(E)}

            def OK(x,y):
                i,t = x
                j,s = y
                if i>j:
                    i,t,j,s = j,s,i,t
                return (i,j) in widths and (s-t)%K>=widths[i,j]

            def compatible(x,y):
                return edge(x[0],y[0]) not in E or OK(x,y)

            def witness(v,u):
                i = v[0]
                for h in roles:
                    if h==i:
                        continue
                    for q in range(K):
                        anchor = (h,q)
                        if not compatible(v,anchor):
                            continue
                        d = {i:v,h:anchor}
                        for j in roles:
                            if j not in d:
                                d[j] = next((j,s) for s in range(K)
                                      if all(compatible((j,s),z) for z in d.values()))
                        assert all(OK(d[a],d[b]) for a,b in E)
                        d[i] = u
                        if sum(OK(d[a],d[b]) for a,b in pairs)<len(E):
                            return True
                return False

            # Simultaneous cyclic translation normalizes the first index.
            for i,j,q in product(roles, roles, range(K)):
                v,u = (i,0),(j,q)
                if v!=u:
                    assert witness(v,u) or witness(u,v)
    assert checked==42 and exceptions==7 and 0<chords<paths
    return checked,paths,chords,exceptions


def tags():
    for b in range(1,14):
        for x in (0,2,4):
            for p in range(1,16):
                assert sum(y >= (p if z%2==0 else b-p)
                           for z in (x,x+1) for y in range(b))==b
            for z in (x,x+1):
                rows = [{p for p in range(1,16) if y >= (p if z%2==0 else b-p)}
                        for y in range(b)]
                assert all(a<b2 and len(b2-a)==1 for a,b2 in zip(rows,rows[1:]))
    # A missing reflection in the odd rows breaks balance.
    assert sum(y>=2 for z in (0,1) for y in range(8))!=8
    for A in (4,8,20):
        for positive in (True,False):
            assert [sum(x >= (p if positive else A-p) for p in range(1,A))
                    for x in range(A)]==list(range(A))
        for J in (3,5,9):
            c = [((J+1)//2)*(A-p)+((J-1)//2)*p for p in range(1,A)]
            assert all(a-b==1 for a,b in zip(c,c[1:]))
        # Equal opposite blocks without sign excess give a collision.
        assert len({(A-p)+p for p in range(1,A)})==1


def images(F,G):
    # Count distinct image edge/vertex sets and all maps independently.
    colors,E = F
    labels,H = G
    R = Counter()
    copies = set()
    for f in permutations(range(len(labels)),len(colors)):
        if any(colors[i]!=labels[a] for i,a in enumerate(f)):
            continue
        if any(H.get(edge(f[i],f[j]))!=c for (i,j),c in E.items()):
            continue
        R.update(f)
        copies.add((frozenset(f),frozenset(edge(f[i],f[j]) for i,j in E)))
    D = Counter()
    for verts,edges in copies:
        D.update(verts)
    return R,D,len(copies)


def fall(d,m):
    return prod(d-i for i in range(m))


def star_controls():
    # Tiny bipartite hosts, all-one, forced-side and mixed colors.
    tested = 0
    for leaves in ([(0,0)]*2,[(0,0)]*3,[(1,0)]*2,
                   [(0,1),(0,2)],[(0,0),(1,0),(1,0)],[(1,1),(1,2),(2,2)]):
        k = len(leaves)
        F = ([0]+[c for c,e in leaves],{(0,i+1):e for i,(c,e) in enumerate(leaves)})
        m = Counter(leaves)
        L = leaves*2
        for mask in (0,1,5,23,117):
            G = ([0]*3+[c for c,e in L],{(z,3+i):e for z in range(3)
                       for i,(c,e) in enumerate(L) if not (mask>>((i+2*z)%7)&1)})
            R,D,total = images(F,G)
            predicted = Counter()
            for z in range(3):
                A = [i for i in range(len(L)) if (z,3+i) in G[1]]
                d = Counter(L[i] for i in A)
                predicted[z] += prod(fall(d[t],m[t]) for t in m)
                for i in A:
                    t = L[i]
                    predicted[3+i] += m[t]*prod(fall(d[s]-(s==t),m[s]-(s==t)) for s in m)
            if len(m)==1 and leaves[0][0]==0:
                for i in range(len(L)):
                    A = [z for z in range(3) if (z,3+i) in G[1]]
                    predicted[3+i] += fall(len(A),k)
                    for z in A:
                        predicted[z] += k*fall(len(A)-1,k-1)
            aut = prod(fall(v,v) for v in m.values())
            assert all(predicted[v]==R[v]==aut*D[v] for v in range(len(G[0])))
            tested += 1
    # A triangle contains three distinct uncolored P3 subgraphs on one vertex set.
    P3 = ([0]*3,{(0,1):0,(0,2):0})
    T = ([0]*3,{(0,1):0,(0,2):0,(1,2):0})
    R,D,t = images(P3,T)
    assert t==3 and R[0]==6 and D[0]==3
    # A four-cycle blowup of P3 also admits the reversed center.
    G = ([0]*4,{(i,j):0 for i in (0,1) for j in (2,3)})
    assert images(P3,G)[2]==4 # not just two centered on one side
    return tested


def colored_blowups():
    # Compare direct injection, image-edge and homomorphism counts under
    # every binary total coloring of eight connected patterns.
    graphs = ("01 12", "01 12 02", "01 12 23", "01 02 03",
              "01 12 23 03", "01 12 02 23", "01 12 02 23 13",
              "01 02 03 12 13 23")
    cases = mixed = image_count = 0
    for graph in graphs:
        pattern = [tuple(map(int, e)) for e in graph.split()]
        r = 1 + max(max(e) for e in pattern)
        position = {e: r+i for i, e in enumerate(pattern)}

        def compatible(f):
            return all(edge(f[i], f[j]) in position for i, j in pattern)

        def color_indices(f):
            return tuple(f) + tuple(position[edge(f[i], f[j])]
                                    for i, j in pattern)

        hom = [(f, color_indices(f)) for f in product(range(r), repeat=r)
               if compatible(f)]
        direct = []
        for p in permutations(range(2*r), r):
            f = tuple(i//2 for i in p)
            if compatible(f):
                eg = tuple(sorted(edge(p[i], p[j]) for i, j in pattern))
                direct.append((p, color_indices(f), eg))

        for c in product(range(2), repeat=r+len(pattern)):
            cases += 1
            accepted = [f for f, cod in hom if tuple(c[i] for i in cod) == c]
            mixed += int(any(len(set(f)) < r for f in accepted))
            aut = sum(len(set(f)) == r for f in accepted)
            scores, image_edges = Counter(), set()
            for p, cod, eg in direct:
                if tuple(c[i] for i in cod) == c:
                    scores.update(p)
                    image_edges.add(eg)
            image_count += len(image_edges)
            degree = Counter()
            for eg in image_edges:
                degree.update(set().union(*eg))  # no isolates in F

            projected = Counter()
            for f in accepted:
                a = Counter(f)
                w = prod((1, 2, 2, 0, 0)[a[i]] for i in range(r))
                for i in a:
                    projected[i] += a[i]*w//2
            assert all(scores[i] == aut*degree[i] == projected[i//2]
                       for i in range(2*r))
    assert (cases, mixed, image_count) == (2400, 376, 42032)
    print("Colored blowups:", cases, "colorings,", mixed,
          "mixed-role cases,", image_count, "images")

if __name__=="__main__":
    colored_blowups()
    print("connected graphs, two-edge paths, chorded, pathless roles:",graph_controls())
    tags()
    print("threshold, pairing and collision controls: passed")
    print("colored star formula instances:",star_controls())
    print("non-induced and role-mixing controls: passed")
