"""Exact period, partition, and nearest-neighbor tests. Python standard library."""
from collections import deque


def require(test, message):
    if not test:
        raise ValueError(message)


def times(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def split(node, factor, reps):
    (x, y), g = node
    yield_from = times(g, factor)
    for q in reps:
        dx, dy = times(g, q)
        yield ((x+dx, y+dy), yield_from)


def binary(node):
    return list(split(node, (1, 1), [(0, 0), (1, 0)]))


def certificate():
    full = ((0, 0), (1, 0))
    first = list(split(full, (2, 1), [(i, 0) for i in range(5)]))
    classes = dict(zip([1, 2, 3], first[:3]))
    c4, rest = binary(first[3])
    classes[4] = c4
    classes[5], classes[6] = binary(rest)
    a, b = binary(first[4])
    five = list(split(b, (2, -1), [(i, 0) for i in range(5)]))
    classes.update(zip(range(7, 11), five[:4]))
    classes.update(zip(range(17, 21), split(five[4], (2, 0),
                   [(0, 0), (1, 0), (0, 1), (1, 1)])))
    unused = [a]
    depth = 0
    for goal, low, high in [(3, 11, 12), (4, 13, 16), (5, 21, 24),
                            (6, 25, 32), (7, 33, 48), (8, 49, 64),
                            (9, 65, 96)]:
        while depth < goal:
            unused = [child for parent in unused for child in binary(parent)]
            depth += 1
        need = high - low + 1
        require(len(unused) >= need, "not enough subcosets")
        classes.update(zip(range(low, high+1), unused[:need]))
        unused = unused[need:]
    require(not unused and set(classes) == set(range(1, 97)), "missing label")
    return classes


def orbit(node, n):
    """Compute the image of a whole ideal coset modulo n, by translations."""
    (x, y), (a, b) = node
    norm = a*a+b*b
    require(norm and (n*a) % norm == (n*b) % norm == 0, "not a period")
    start = (x % n, y % n)
    seen, stack = {start}, [start]
    while stack:
        u, v = stack.pop()
        for dx, dy in ((a, b), (-b, a)):
            nxt = ((u+dx) % n, (v+dy) % n)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    require(len(seen)*norm == n*n, "wrong orbit size")
    return {u*n+v for u, v in seen}


def make_tile(classes, n):
    tile = [0]*(n*n)
    for color, node in classes.items():
        for i in orbit(node, n):
            require(tile[i] == 0, "overlap")
            tile[i] = color
    require(all(tile), "uncovered point")
    return tile


def neighbors(n):
    return [(((x+1) % n)*n+y, ((x-1) % n)*n+y, x*n+(y+1) % n,
             x*n+(y-1) % n) for x in range(n) for y in range(n)]


def closest(cells, n, graph):
    """Minimum among all distinct periodic lifts, including same-cell lifts."""
    require(bool(cells), "empty class")
    owner = [-1]*(n*n)
    dist = [0]*(n*n)
    todo = deque(cells)
    for i in cells:
        owner[i] = i
    best = n  # nonzero self-translate, attained even for a singleton
    while todo:
        u = todo.popleft()
        for v in graph[u]:
            if owner[v] < 0:
                owner[v] = owner[u]
                dist[v] = dist[u]+1
                todo.append(v)
            elif owner[v] != owner[u]:
                best = min(best, dist[u]+dist[v]+1)
    return best


def check_distance(cells, label, n, graph):
    m = closest(cells, n, graph)
    require(m > max(2, label-1), "packing violation")
    return m


def rejected(message, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        require(str(exc) == message, "unexpected rejection: "+str(exc))
    else:
        raise ValueError("negative control accepted: "+message)


def main():
    n = 160
    classes = certificate()
    tile = make_tile(classes, n)
    cells = [[] for _ in range(97)]
    for pos, color in enumerate(tile):
        cells[color].append(pos)
    graph = neighbors(n)
    for color in range(1, 97):
        actual = check_distance(cells[color], color, n, graph)
        a, b = classes[color][1]
        require(actual == abs(a)+abs(b), "wrong exact minimum")

    overlap = dict(classes)
    overlap[2] = overlap[1]
    rejected("overlap", make_tile, overlap, n)
    rejected("uncovered point", make_tile, {i:v for i,v in classes.items() if i != 96}, n)
    small = neighbors(8)
    rejected("packing violation", check_distance, [8, 56], 1, 8, small)
    rejected("packing violation", check_distance, [1, 7], 1, 8, small)
    rejected("packing violation", check_distance, [0], 9, 8, small)
    rejected("packing violation", check_distance, cells[4], 96, n, graph)
    rejected("not a period", orbit, classes[96], 159)
    print("[OK] 160 x 160 tile: 25600 sites covered once, 96 nonempty colors;")
    print("[OK] all 96 exact periodic distances, both seams and self-translates;")
    print("[OK] 7 negative controls rejected.")


if __name__ == "__main__":
    main()
