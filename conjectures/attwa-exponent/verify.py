"""Exact controls for an analytic proof (not a replacement for that proof)."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from collections import Counter, deque


def check(ok):
    if not ok:
        raise ValueError("certificate check failed")


def graph(n, edges):
    g = [set() for _ in range(n)]
    for a, b in edges:
        check(0 <= a < n and 0 <= b < n and a != b)
        check(b not in g[a])
        g[a].add(b)
        g[b].add(a)
    return g


def omit_distance(g, a, b):
    todo = deque([(a, 0)])
    seen = {a}
    while todo:
        v, d = todo.popleft()
        if v == b:
            return d
        for u in g[v] - seen:
            if not (v == a and u == b):
                seen.add(u)
                todo.append((u, d+1))
    return None


def has_theta(g):
    # Direct characterization: a simple 6-path and seven unused common neighbors.
    for a, b in combinations(range(len(g)), 2):
        common = g[a] & g[b]
        if len(common) < 7:
            continue
        def visit(cur, used, length):
            if len(common-used) < 7:
                return False
            if length == 5:
                return b in g[cur]
            return any(visit(v, used | {v}, length + 1)
                       for v in g[cur] - used - {b})
        if visit(a, {a}, 0):
            return True
    return False


def target():
    short = [(u,v) for u in (0,1) for v in range(2,9)]
    path = [0,9,10,11,12,13,1]
    long = list(zip(path, path[1:]))
    edges = short+long
    g = graph(14, edges)
    check(len(edges) == 20)
    check(all((u in {0,1,10,12}) != (v in {0,1,10,12}) for u,v in edges))
    check(has_theta(g))
    check([omit_distance(g, *e) for e in edges] == [3]*14+[7]*6)
    for i, (a,b) in enumerate(edges):
        reduced = graph(14, edges[:i]+edges[i+1:])
        check(not has_theta(reduced))
        if i >= len(short):
            j = i-len(short)
            check(len(reduced[0] & reduced[1]) == 7)
            check(path[j] == a and path[6-(5-j)] == b)
    for t in (9,10):
        check(has_theta(graph(4+t, product(range(4),range(4,4+t)))) == (t==10))
    # Auxiliary 4-cycle: one edge with seven labels, three distinct
    # witnesses outside that set. Collapsing two witnesses fails.
    for end in (12,13):
        lookup = {(0,1): range(4,11), (1,2): [11], (2,3): [12], (3,0): [end]}
        example = graph(14, set((u,v) for e, labels in lookup.items()
                                for u in e for v in labels))
        check(has_theta(example) == (end==13))
    check(sum(b[:2]==(0,0) and sum(b)==7 for b in product(range(2),repeat=9)) == 1)


def aux():
    # Exhaust all simple J of orders 1 through 5 (also tests padding).
    count = 0
    for D in range(1,6):
        edges = list(combinations(range(D),2))
        for mask in range(1 << len(edges)):
            g = graph(D, (e for j,e in enumerate(edges) if (mask>>j)&1))
            walks = sum(len(u&v)**2 for u,v in product(g, repeat=2))
            distinct = sum(b in g[a] and c in g[b] and d in g[c] and a in g[d]
                           for a,b,c,d in permutations(range(D),4))
            check(0 <= walks-distinct <= 2*D**3)
            check(walks*D**4 >= (2*mask.bit_count())**4)
            count += 1
    return count


def powers():
    T = Q(4,5)
    deleted = 1+4*(1-T)
    clashes = 3+T
    remaining = (4+clashes)/4
    check(deleted == Q(9,5) < remaining == Q(39,20))
    check(2+3*7+3 == 26 < 4**4)
    check(3+3 < 7)
    check(1/(remaining+5) == Q(20,139) > Q(1,7))


def reachable(g, start, steps):
    seen = {start}
    for _ in range(steps):
        seen = {v for u in seen for v in g[u]}
    return seen


def deletions():
    # Distinct placements of the 20-edge subgraph in K_{4,10}.
    # Recover both tips by walks, always ordering terminals by decreasing ID.
    labels = set(range(4, 14))
    copies = set()
    modes = Counter()
    for a, b, c, d in permutations(range(4)):
        if a > b:
            continue
        for x, y, z in permutations(labels, 3):
            short = set(product((a, b), labels - {x, y, z}))
            long = {(a, x), (c, x), (c, y), (d, y), (d, z), (b, z)}
            edges = frozenset(short | long)
            check(len(edges) == 20 and edges not in copies)
            copies.add(edges)
            g = [set() for _ in range(14)]
            for u, v in edges:
                g[u].add(v)
                g[v].add(u)
            for u, v in edges:
                g[u].remove(v)
                g[v].remove(u)
                if (u, v) in short:
                    check(v in reachable(g, u, 3))
                    modes['short'] += 1
                else:
                    check(len(g[a] & g[b]) >= 7)
                    hits = []
                    for j in range(6):
                        left = reachable(g, b, j)
                        right = reachable(g, a, 5-j)
                        if (u in left and v in right) or (v in left and u in right):
                            hits.append(j)
                    check(len(hits) == 1)
                    modes[hits[0]] += 1
                g[u].add(v)
                g[v].add(u)
    check(len(copies) == 8640)
    check(modes == Counter({'short': 14*8640, **{j: 8640 for j in range(6)}}))
    print(len(copies), 'placements;', sum(modes.values()), 'deletions', modes)


def labels():
    # Every possible collision pattern on three representatives relative
    # to a fixed 7-set with three extra labels. Check the actual vertex map.
    good = 0
    for x, y, z in product(range(10), repeat=3):
        images = [10, 11, 12, 13, *range(7), x, y, z]
        defects = [x < 7, y < 7, z < 7, x == y, x == z, y == z]
        check((len(set(images)) == 14) == (not any(defects)))
        good += not any(defects)
    check(good == 6)
    print('representative triples: 1000, injective:', good)


def local():
    # Check the machinery on a single pivot with deliberately overlapping
    # selections. Hosts need not be H-free: only the 4-label cap is assumed.
    # U has nine vertices, so that cap always holds. D is the actual maximum
    # degree of the incidence host. K_{9,7} forces complete deletion.
    U = range(9)
    cases = Counter()
    for q in range(7, 17):
        for core in range(1, 8):
            for k in range(1, 6):
                sets = {}
                for a, b in combinations(U, 2):
                    if (a + 2*b + k) % 7 == 0 and k > 1:
                        continue
                    s = set(range(core))
                    for i in range(7-core):
                        s.add(core + (i + a*k + b) % (q-core))
                    check(len(s) == 7 and 0 in s)
                    sets[a, b] = sets[b, a] = s
                N = [set().union(*(sets[a, b] for b in U if (a,b) in sets))
                     for a in U]
                D = max(9, max(map(len, N)))
                heavy = []
                for a in U:
                    counts = Counter(z for b in U if (a,b) in sets for z in sets[a,b])
                    h = {z for z in counts if counts[z]**5 >= D**4}
                    check(len(h)**5 <= 7**5 * D)
                    heavy.append(h)
                rep = {}
                for a, b in combinations(U, 2):
                    if (a,b) not in sets:
                        continue
                    s = sets[a,b]
                    if max(len(s & heavy[a]), len(s & heavy[b])) >= 4:
                        continue
                    rep[a,b] = rep[b,a] = min(s - heavy[a] - heavy[b])
                lost = (len(sets) - len(rep))//2
                check(lost <= 9*sum(sum(1 for _ in combinations(h,4)) for h in heavy))
                cases['deleted'] += lost
                for a in U:
                    mult = Counter(rep[a,b] for b in U if (a,b) in rep)
                    check(all(n**5 < D**4 for n in mult.values()))
                clash = [0]*6
                for a,b,c,d in permutations(U, 4):
                    if not all(e in rep for e in ((a,b), (b,c), (c,d), (d,a))):
                        continue
                    x,y,z = rep[b,c], rep[c,d], rep[d,a]
                    s = sets[a,b]
                    bad = [x in s, y in s, z in s, x == y, y == z, x == z]
                    for i, v in enumerate(bad):
                        clash[i] += v
                    if not any(bad):
                        check(len(s | {x,y,z}) == 10 and s <= N[a] & N[b])
                        check(x in N[b] & N[c] and y in N[c] & N[d] and z in N[d] & N[a])
                        cases['embeddings'] += 1
                    else:
                        cases['defective'] += 1
                for n, factor in zip(clash, [7]*3 + [1]*3):
                    check(n**5 <= factor**5 * D**19)
                cases['hosts'] += 1
    check(all(cases[s] for s in ('deleted', 'embeddings', 'defective')))
    check(cases == Counter(hosts=350, deleted=5813, defective=275278, embeddings=2138))
    print('pivot tests:', cases)


if __name__ == '__main__':
    target()
    powers()
    check(1/(5 + (7 + Q(4,5))/4) - Q(1,7) == Q(1,973))
    check(aux() == 1099)
    deletions()
    labels()
    local()
    print("PASS: target, 20 edge deletions, embedding controls, powers, "
          "1099 auxiliary graphs, placements, label collisions and pivots")
