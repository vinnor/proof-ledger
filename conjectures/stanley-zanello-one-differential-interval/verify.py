"""Exact rank-extension search for ordinary 1-differential posets (Python 3.10+).

Run without arguments. No data files, random seeds, or external packages.
A mask is the set of lower covers of one vertex. Lists preserve multiplicities.
"""
from collections import Counter, defaultdict, deque
from math import lcm


PREFIX = (1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231)
COUNTS = (1, 1, 1, 1, 3, 1, 5, 12, 15, 1, 4, 1, 1, 1, 1)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def transpose(rows, n):
    columns = [0] * n
    for i, row in enumerate(rows):
        for j in bits(row):
            columns[j] |= 1 << i
    return columns


def check(old, new):
    """Directly check *all* diagonal and off-diagonal incidences, including zeros."""
    assert all(0 < b < 1 << len(old) for b in new), "invalid block"
    up = transpose(new, len(old))
    for i, a in enumerate(old):
        assert up[i].bit_count() == a.bit_count() + 1, "diagonal"
        for j in range(i):
            assert (up[i] & up[j]).bit_count() == (a & old[j]).bit_count() <= 1, "pair"


def local_options(old):
    """Enumerate local clique partitions of each neighborhood, not just maximal cliques."""
    graph = [sum(1 << j for j, b in enumerate(old) if j != i and a & b)
             for i, a in enumerate(old)]

    def cliques(pool):
        yield 0
        while pool:
            bit = pool & -pool
            pool ^= bit
            for rest in cliques(pool & graph[bit.bit_length() - 1]):
                yield bit | rest

    def partitions(pool, slots):
        if not pool:
            yield ()
            return
        if slots == 0:
            return
        if slots == 1:
            if all(pool & ~(graph[i] | (1 << i)) == 0 for i in bits(pool)):
                yield (pool,)
            return
        pivot = pool & -pool
        for rest in cliques(graph[pivot.bit_length() - 1] & pool):
            group = pivot | rest
            for tail in partitions(pool ^ group, slots - 1):
                yield (group,) + tail

    options = []
    for i, a in enumerate(old):
        quota = a.bit_count() + 1
        options.append([(tuple(g | (1 << i) for g in groups), quota - len(groups))
                        for groups in partitions(graph[i], quota)])
    return graph, options


def extensions(old, lo, hi):
    """Generate unnamed upper layers with old labels fixed and size in [lo,hi]."""
    graph, options = local_options(old)
    scale = lcm(*(b.bit_count() for opts in options for groups, _ in opts for b in groups))
    by_block = [defaultdict(int) for _ in old]
    weights = []
    for i, opts in enumerate(options):
        costs = []
        for o, (groups, singles) in enumerate(opts):
            costs.append(scale * singles + sum(scale // b.bit_count() for b in groups))
            for b in groups:
                by_block[i][b] |= 1 << o
        weights.append(costs)

    # For each edge, group the two endpoint domains by the proposed common block.
    arcs = [[] for _ in old]
    for i in range(len(old)):
        for j in bits(graph[i]):
            pairs = [(dom, by_block[j].get(b, 0)) for b, dom in by_block[i].items()
                     if b & (1 << j)]
            arcs[i].append((j, pairs))

    def visit(dom, changed):
        pending = deque(changed)
        active = set(pending)
        while pending:
            i = pending.popleft()
            active.remove(i)
            for j, pairs in arcs[i]:
                allowed = 0
                for lhs, rhs in pairs:
                    if dom[i] & lhs:
                        allowed |= rhs
                keep = dom[j] & allowed
                if not keep:
                    return
                if keep != dom[j]:
                    dom[j] = keep
                    if j not in active:
                        pending.append(j)
                        active.add(j)

        lower = upper = 0
        best = None
        for i, mask in enumerate(dom):
            if not mask:
                return
            w = [weights[i][a] for a in bits(mask)]
            lower += min(w)
            upper += max(w)
            if len(w) > 1 and (best is None or len(w) < best[0]):
                best = (len(w), i)
        if lower > hi * scale or upper < lo * scale:
            return
        if best is None:
            blocks = []
            for i, mask in enumerate(dom):
                groups, singles = options[i][mask.bit_length() - 1]
                blocks.extend(b for b in groups if b & -b == 1 << i)
                blocks.extend([1 << i] * singles)
            assert lower == len(blocks) * scale == upper and lo <= len(blocks) <= hi
            yield tuple(blocks)
            return
        i = best[1]
        for a in bits(dom[i]):
            branch = dom.copy()
            branch[i] = 1 << a
            yield from visit(branch, [i])

    yield from visit([(1 << len(opts)) - 1 for opts in options], range(len(old)))


def reflect(old, n_lower, trade=False):
    fibers = transpose(old, n_lower)
    assert all(fibers)
    blocks = fibers + [1 << i for i in range(len(old))]
    if trade:
        triples = [b for b in fibers if b.bit_count() == 3]
        u, v = next((u, v) for j, u in enumerate(triples) for v in triples[:j] if not u & v)
        for triple in (u, v):
            blocks.remove(triple)
            for i in bits(triple):
                blocks.remove(1 << i)
                blocks.append(triple ^ (1 << i))
    check(old, blocks)
    return tuple(blocks)


def controls():
    def expect_invalid(old, new, reason):
        try:
            check(old, new)
        except AssertionError as exc:
            assert str(exc) == reason
        else:
            raise AssertionError("mutation accepted")

    # Two identical singletons are distinct vertices, not one identified vertex.
    assert list(extensions((1,), 0, 3)) == [(1, 1)]
    assert not list(extensions((1,), 1, 1))
    # On the three-vertex common-lower triangle there are exactly two choices:
    # one triple and three singletons, or the three distinct pairs.
    opts = {tuple(sorted(b)) for b in extensions((1, 1, 1), 0, 9)}
    assert opts == {(1, 2, 4, 7), (3, 5, 6)}
    for b in opts:
        check((1, 1, 1), b)
    expect_invalid((1,), (1,), "diagonal")
    expect_invalid((1, 1), (1, 1, 2, 2), "pair")  # diagonal counts are correct
    expect_invalid((1,), (1, 1, 0), "invalid block")
    # Disjoint old covers: two of each singleton, never a shared block.
    assert list(extensions((1, 2), 4, 4)) == [(1, 1, 2, 2)]


def main():
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    controls()
    states = [(1,)]  # rank one over the unique minimum
    for n, (size, expected) in enumerate(zip(PREFIX[2:], COUNTS), 2):
        new_states = []
        for old in states:
            for b in extensions(old, size, size):
                check(old, b)
                new_states.append(b)
        states = new_states  # never collapse states by size, equality, or isomorphism
        print(f"rank {n}: size {size}, surviving branches {len(states)}", flush=True)
        assert len(states) == expected
    freq = Counter()
    endpoints = {}
    for old in states:
        for b in extensions(old, 297, 299):
            check(old, b)
            freq[len(b)] += 1
            endpoints.setdefault(len(b), b)
    assert freq == {297: 1, 299: 2}
    print("rank 17 multiplicities for 297, 298, 299:", *(freq[n] for n in (297, 298, 299)))
    for p in (297, 299):
        b = endpoints[p]
        c = reflect(b, PREFIX[-1], trade=(p == 299))
        d = reflect(c, p, trade=(p == 299))
        assert (len(c), len(d)) == (528, 825)
        print(f"checked endpoint {p}: ranks 18 and 19 have sizes {len(c)}, {len(d)}")
    print("[OK] stanley-zanello-one-differential-interval: exhaustive finite gap and both endpoints")
    # The published reflection argument, not a finite tail check, supplies all later ranks.


if __name__ == "__main__":
    main()
