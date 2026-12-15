"""Exact finite checks for diametral packing. Run with Python 3.12+, without -O."""
from collections import deque
from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O; assertions are part of this check.")


def distances(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    d = []
    for s in range(n):
        row = [-1] * n
        row[s] = 0
        queue = deque([s])
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if row[u] < 0:
                    row[u] = row[v] + 1
                    queue.append(u)
        if -1 in row:
            return None
        d.append(row)
    return d


def packing(n, edges, bags, links):
    """Value and attaining arcs. Keep small witnesses directly, not pointers."""
    tree = [set() for _ in bags]
    for i, j in links:
        tree[i].add(j)
        tree[j].add(i)

    def connected(nodes):
        assert nodes
        work = [min(nodes)]
        seen = set(work)
        for i in work:
            fresh = (tree[i] & nodes) - seen
            work.extend(fresh)
            seen.update(fresh)
        return seen == nodes

    assert len(links) == len(bags) - 1 and connected(set(range(len(bags))))
    assert set.union(*bags) == set(range(n))
    for v in range(n):
        assert connected({i for i, bag in enumerate(bags) if v in bag})
    assigned = [[] for _ in bags]
    for u, v in sorted(edges):
        node = next(i for i, bag in enumerate(bags) if {u, v} <= bag)
        assigned[node].append((u, v))
    d = distances(n, edges)
    assert d is not None
    diameter = max(map(max, d))

    def demand(v, s):
        if s == -1:
            return (0, 0)
        return (int(d[s][v] > 0), int(d[s][v] < diameter))

    def offer(table, state, witness):
        if state not in table or witness[0] > table[state][0]:
            table[state] = witness

    def lift(bag, table, target):
        bag = list(bag)
        for v in sorted(set(bag) - set(target)):
            i = bag.index(v)
            out = {}
            for state, (value, arcs) in table.items():
                s, a, b = state[i]
                if (a, b) == demand(v, s):
                    offer(out, state[:i] + state[i+1:], (value + int(s == v), arcs))
            table = out
            bag.pop(i)
        for v in sorted(set(target) - set(bag)):
            i = sum(u < v for u in bag)
            table = {st[:i] + ((s, 0, 0),) + st[i:]: w
                     for st, w in table.items() for s in range(-1, n)}
            bag.insert(i, v)
        assert tuple(bag) == target
        return table

    def introduce_edge(bag, table, u, v):
        i, j = bag.index(u), bag.index(v)
        out = dict(table)
        for state, (value, arcs) in table.items():
            s, a, b = state[i]
            if s < 0 or state[j][0] != s:
                continue
            _, c, e = state[j]
            nxt = list(state)
            if d[s][v] == d[s][u] + 1 and not b and not c:
                nxt[i], nxt[j], arc = (s, a, 1), (s, 1, e), (u, v)
            elif d[s][u] == d[s][v] + 1 and not e and not a:
                nxt[j], nxt[i], arc = (s, c, 1), (s, 1, b), (v, u)
            else:
                continue
            # Strict distance increase already ensures both demands are one.
            offer(out, tuple(nxt), (value, arcs + (arc,)))
        return out

    def labels(state):
        return tuple(s for s, _, _ in state)

    joins = 0

    def join(bag, left, right):
        nonlocal joins
        joins += 1
        index = {}
        for st, witness in right.items():
            index.setdefault(labels(st), []).append((st, witness))
        out = {}
        for st, (x, arcs) in left.items():
            for other, (y, more) in index.get(labels(st), ()):
                key = tuple((s, a+c, b+e) for (s, a, b), (_, c, e) in zip(st, other))
                if all(a <= demand(v, s)[0] and b <= demand(v, s)[1]
                       for v, (s, a, b) in zip(bag, key)):
                    offer(out, key, (x+y, arcs+more))
        return out

    def solve(i, parent):
        bag = tuple(sorted(bags[i]))
        table = None
        for j in sorted(tree[i] - {parent}):
            child, below = solve(j, i)
            raised = lift(child, below, bag)
            table = raised if table is None else join(bag, table, raised)
        if table is None:
            table = lift((), {(): (0, ())}, bag)
        for u, v in assigned[i]:
            table = introduce_edge(bag, table, u, v)
        return bag, table

    bag, table = solve(0, -1)
    value, arcs = lift(bag, table, ())[()]
    return value, arcs, joins


def oracle(n, edges):
    """Floyd-Warshall, enumerate simple paths, then exact mask packing."""
    d = [[n + 1] * n for _ in range(n)]
    for u in range(n):
        d[u][u] = 0
    for u, v in edges:
        d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    diameter = max(map(max, d))
    assert diameter < n
    masks = set()

    def visit(s, u, mask, length):
        if length == diameter:
            if d[s][u] == diameter:
                masks.add(mask)
            return
        for v in range(n):
            if d[u][v] == 1 and not (mask >> v) & 1:
                visit(s, v, mask | (1 << v), length + 1)

    for s in range(n):
        visit(s, s, 1 << s, 0)

    @cache
    def pack(free):
        return max((1 + pack(free ^ p) for p in masks if p & free == p), default=0)

    return pack((1 << n) - 1), d


def valid(value, arcs, d):
    """Reconstruct from arcs alone and check against independent distances."""
    diameter = max(map(max, d))
    if diameter == 0:
        return value == 1 and not arcs
    successor = dict(arcs)
    targets = set(successor.values())
    if len(successor) != len(arcs) or len(targets) != len(arcs):
        return False
    starts = set(successor) - targets
    if len(starts) != value or len(arcs) != diameter * value:
        return False
    seen = set()
    for s in starts:
        u = s
        seen.add(u)
        for _ in range(diameter):
            v = successor.get(u)
            if v is None or d[u][v] != 1 or v in seen:
                return False
            seen.add(v)
            u = v
        if u in successor or d[s][u] != diameter:
            return False
    return True


def tests():
    count = joins = 0

    def check(n, edges, bags, links, expected=None):
        nonlocal count, joins
        answer, d = oracle(n, edges)
        assert expected is None or answer == expected
        value, arcs, j = packing(n, edges, bags, links)
        assert value == answer and valid(value, arcs, d), (n, edges, value, answer)
        count += 1
        joins += j
        return answer

    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = {e for i, e in enumerate(pairs) if mask >> i & 1}
            if distances(n, edges) is not None:
                check(n, edges, [set(range(n))], [])
    assert count == 44

    # Two hubs and four independent leaves; all nonempty hub neighbourhoods.
    # Root first at the centre and then at a leaf bag.
    histogram = [0, 0, 0]
    for choices in product((1, 2, 3), repeat=4):
        for linked in (False, True):
            edges = {(h, v) for v, mask in enumerate(choices, 2)
                     for h in (0, 1) if mask >> h & 1}
            if linked:
                edges.add((0, 1))
            if distances(6, edges) is None:
                continue
            bags = [{0, 1}] + [{0, 1, v} for v in range(2, 6)]
            answer = check(6, edges, bags, [(0, i) for i in range(1, 5)])
            histogram[answer] += 1
            bags[0], bags[1] = bags[1], bags[0]
            check(6, edges, bags, [(1, i) for i in (0, 2, 3, 4)], answer)
    assert histogram == [0, 124, 22]

    check(3, {(0, 1), (1, 2)}, [{1}, {0, 1}, {1, 2}], [(0, 1), (0, 2)], 1)
    check(2, {(0, 1)}, [{0}, {0, 1}, {0}], [(0, 1), (0, 2)], 1)
    for n in (7, 16, 32):
        edges = [(i, i+1) for i in range(n-1)]
        check(n, set(edges), [set(e) for e in edges], edges[:-1], 1)
    for n in range(3, 11):
        check(n, {(i, i+1) for i in range(n-1)} | {(0, n-1)},
              [{0, i, i+1} for i in range(1, n-1)], [(i, i+1) for i in range(n-3)])
    # Large single bags avoided for the two K7 examples; oracle only.
    for missing, answer in [({(0, 1)}, 1), ({(0, 1), (2, 3)}, 2)]:
        assert oracle(7, set(combinations(range(7), 2)) - missing)[0] == answer

    # An apparent 2-edge path inside the triangle is not a geodesic.
    edges = {(0, 1), (1, 2), (0, 2), (2, 3)}
    check(4, edges, [{0, 1, 2}, {2, 3}], [(0, 1)], 1)
    _, d = oracle(4, edges)
    assert valid(1, ((0, 2), (2, 3)), d)
    assert not valid(1, ((0, 1), (1, 2)), d)
    assert not valid(1, ((0, 2),), d)
    _, star = oracle(5, {(0, i) for i in range(1, 5)})
    assert not valid(2, ((1, 0), (0, 2), (3, 0), (0, 4)), star)
    assert not valid(2, ((1, 0), (0, 2), (1, 0), (0, 2)), star)
    assert count == 350 and joins == 732
    print(f"PASS: {count} optimum and witness checks, {joins} joins, "
          "2 K7 oracle cases, 4 rejected witnesses")


if __name__ == "__main__":
    tests()
