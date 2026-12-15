"""Finite endpoint-allocation and adjacent-wire checks, not a topology proof."""

from itertools import combinations, product


def require(condition, description):
    if not condition:
        raise ValueError(description)


def splits(left, right):
    if right-left > 1:
        cut = (left+right)//2
        yield left, cut, right
        yield from splits(left, cut)
        yield from splits(cut, right)


def alternating(p, q):
    a, b = p
    c, d = q
    return a < c < b < d or c < a < d < b


def allocation(n):
    chords = list(combinations(range(n), 2))
    membership = dict.fromkeys(chords, 0)
    seen = set()
    crossing_class_members = 0

    def add(red, blue):
        nonlocal crossing_class_members
        for p in red+blue:
            membership[p] += 1
        for p, q in product(red, blue):
            if len(set(p+q)) != 4:
                continue
            if alternating(p, q):
                crossing_class_members += 1
            else:
                seen.add(tuple(sorted((p, q))))

    def mirror(c):
        return n-1-c[1], n-1-c[0]

    for a, c, b in splits(0, n):
        add([p for p in chords if a <= p[1] < c],
            [p for p in chords if c <= p[0] < b])
        for left, mid, right, reorient in (
                (a, c, b, lambda p: p), (n-b, n-c, n-a, mirror)):
            oriented = [reorient(p) for p in chords]
            outer = [reorient(p) for p in oriented
                     if left <= p[0] < mid and p[1] >= right]
            exits = [reorient(p) for p in oriented
                     if mid <= p[0] < right <= p[1]]
            caps = [reorient(p) for p in oriented
                    if mid <= p[0] < p[1] < right]
            add(outer, exits)
            add(outer, caps)
    expected = set()
    for i, j, k, l in combinations(range(n), 4):
        expected.add(((i, j), (k, l)))
        expected.add(((i, l), (j, k)))
        require(((i, k), (j, l)) not in seen, "alternating endpoints accepted")
    require(seen == expected, "a nonalternating pair was not covered")
    require(max(membership.values()) <= 10*(n-1).bit_length(),
            "the per-chord membership bound failed")
    return len(seen), crossing_class_members


def wire(order, seen):
    if len(order) == 1:
        return order
    m = len(order)//2
    a, b = wire(order[:m], seen), wire(order[m:], seen)
    out = a+b

    def event(u, v, touch):
        slot = out.index(u)
        require(out[slot+1:slot+2] == [v], "nonadjacent wire event")
        key = tuple(sorted((u, v)))
        require(key not in seen, "second meeting of a wire pair")
        seen[key] = touch
        if not touch:
            out[slot:slot+2] = [v, u]

    for i, v in enumerate(b):
        for j in range(m-1, i, -1):
            event(a[j], v, False)
        event(a[i], v, True)
    require(out == [v for pair in zip(a, b) for v in pair], "not interleaved")
    return out


def main():
    sizes = [allocation(n) for n in range(4, 33)]
    require(sum(x for x, _ in sizes) == 474672, "allocation fixture count")
    require(sum(y for _, y in sizes) > 0, "no crossing-pair negative control")
    for k in range(1, 10):
        n = 1 << k
        seen = {}
        order = wire(list(range(n)), seen)
        require(sorted(order) == list(range(n)), "not all wires survived")
        require(sum(seen.values()) == n*k//2, "wrong number of touches")
        crossings = len(seen)-sum(seen.values())
        missing = n*(n-1)//2-len(seen)
        require(crossings == missing == (n*(n-1)-n*k)//4,
                "wrong crossing or missing pair count")
        require(all(t == ((i^j).bit_count() == 1)
                    for (i, j), t in seen.items()), "touch pair labels")
        if k > 1:
            require(missing > 0, "unexpected precisely-once arrangement")
    print("PASS: 474672 nonalternating endpoint pairs; crossing controls; "
          "dyadic wire counts through 512.")


if __name__ == "__main__":
    main()
