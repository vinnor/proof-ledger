#!/usr/bin/env python3
"""Exact finite certificates for Knuth's thin closed-leaper-tour problem."""
from collections import defaultdict

# Four transition strings, followed by outgoing port labels (hexadecimal).
TILES = {
    "A": ("UDNDXD", "UDUDUD", "UDUDUD", "UDDDUD", "01467a"),
    "B": ("NXUNXD", "UXUNUD", "UDUUUD", "UUXUND", "0146ab"),
    "C": ("NXDDXN", "UDNDXD", "UDDDUD", "UNDXDD", "0146ab"),
    "D": ("UDUDUD", "UDUDUD", "UDDDUD", "UNUXUD", "123468"),
}
PAIRINGS = {
    "A": "L1:R6:9 L2:L6:9 L3:R4:1 L4:R7:1 L8:Ra:5 R0:R1:5",
    "B": "L0:R1:1 L1:R0:1 L4:R4:13 L6:Ra:13 L7:R6:1 La:Rb:1",
    "C": "L0:R1:1 L1:R0:1 L4:R4:13 L6:R6:13 La:Rb:1 Lb:Ra:1",
    "D": "L0:R1:1 L1:R4:7 L4:R8:7 L6:R6:5 La:Lb:5 R2:R3:5",
}
BASE_CYCLE = ("A0 A1 B0 C1 D4 A7 B6 C6 D6 D2 D3 A4 "
              "B4 C4 D8 Aa Bb Ca Cb Ba A6 D1 C0 B1").split()


class Invalid(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Invalid(why)


def join(graph, a, b):
    require(a != b and b not in graph[a], "loop or duplicate edge")
    graph[a].add(b)
    graph[b].add(a)


def arcs(c, q):
    u, v, w, z, _ = TILES[c]
    for y, word in enumerate([u, v] + ["UDUDUD"] * (q - 4) + [w, z]):
        for j, letter in enumerate(word):
            for step in {"U": (1,), "D": (-1,), "N": (), "X": (-1, 1)}[letter]:
                require(0 <= j + step < 6, "off-board internal edge")
                yield (y, j), (y + 1, j + step)


def local(c, prev, seam_shift):
    g = defaultdict(set)
    for a, b in arcs(c, 4):
        join(g, a, b)
    for digit in TILES[c][4]:
        z = int(digit, 16)
        join(g, "R" + digit, (4 * (z % 2), z // 2))
    for digit in TILES[prev][4]:
        z = int(digit, 16)
        join(g, "L" + digit, (4 * (1 - z % 2), z // 2 + seam_shift))
    cells = {(y, j) for y in range(5) for j in range(6)}
    ends = {a for a in g if isinstance(a, str)}
    require(set(g) == cells | ends and len(ends) == 12, "prototype size")
    require(all(len(g[a]) == (1 if a in ends else 2) for a in g), "prototype degrees")
    for j in range(6):
        require({y for y, _ in g[2, j]} == {1, 3}, "strand incidence")
    seen, paths = set(), {}
    for start in sorted(ends):
        if start in seen:
            continue
        last, a, num = None, start, 0
        while True:
            require(a not in seen, "repeated prototype vertex")
            seen.add(a)
            num += a in cells
            choices = g[a] - {last}
            if not choices:
                break
            require(len(choices) == 1, "branching path")
            last, a = a, next(iter(choices))
        paths[(start, a)] = num
    require(seen == set(g), "uncovered prototype cell")
    return paths


def stated(c):
    result = {}
    for item in PAIRINGS[c].split():
        a, b, n = item.split(":")
        result[a, b] = int(n)
    return result


def connected_cycle(g):
    require(bool(g) and all(len(nb) == 2 for nb in g.values()), "not 2-regular")
    root = next(iter(g))
    pending, seen = [root], {root}
    while pending:
        a = pending.pop()
        for b in g[a] - seen:
            seen.add(b)
            pending.append(b)
    require(len(seen) == len(g), "not one cycle")


def check_local():
    base = defaultdict(set)
    for i, c in enumerate("ABCD"):
        prev = "ABCD"[i - 1]
        paths = local(c, prev, int(c == "A"))
        require(paths == stated(c), "pairing or path length mismatch")
        if c == "C":
            transfer = {a[1]: b[1] for a, b in paths}
            require(all(a.startswith("L") and b.startswith("R") for a, b in paths),
                    "tile C is not all through-paths")
            require(set(transfer) == set("0146ab") and
                    all(transfer[transfer[z]] == z for z in transfer), "C squared")
        def glued(z):
            return (prev if z[0] == "L" else c) + z[1]
        for a, b in paths:
            join(base, glued(a), glued(b))
    connected_cycle(base)
    require(len(set(BASE_CYCLE)) == len(BASE_CYCLE) == 24 and
            set(base) == set(BASE_CYCLE), "base coverage")
    for pos, end in enumerate(BASE_CYCLE):
        require(BASE_CYCLE[pos - 1] in base[end], "base order")


def build(q):
    require(q >= 4 and q % 2 == 0, "q must be even and at least 4")
    g = defaultdict(set)
    for r, c in enumerate("AB" + "C" * (q - 3) + "D"):
        for (y, j), (v, h) in arcs(c, q):
            join(g, (y, j*q+r), (v, h*q+r))
        for digit in TILES[c][4]:
            z = int(digit, 16)
            x, y = (z//2)*q+r, (z%2)*q
            join(g, (y, x), (q-y, x+1))
    return g


def check_board(q, g):
    require(set(g) == {(y, x) for y in range(q+1) for x in range(6*q)},
            "physical board coverage")
    for (y, x), nb in g.items():
        for v, w in nb:
            require((abs(y-v), abs(x-w)) in ((1, q), (q, 1)), "illegal move")
    connected_cycle(g)


def neighbours(q, n, u):
    y, x = u
    return {(y+dy, x+dx) for a, b in ((1, q), (q, 1))
            for dy in (a, -a) for dx in (b, -b)
            if 0 <= y+dy <= q and 0 <= x+dx < n}


def verify_lower(k, n):
    q = 2*k
    r = 0 if n <= 5*q else q-1
    require(list(range(r, n, q)) == [r+j*q for j in range(5)], "five columns")
    S = {(y, r+j*q) for y in range(2, q, 2) for j in (0, 2, 4)}
    T = {(y, r+j*q) for y in range(1, q, 2) for j in (1, 3)}
    require(S.isdisjoint(T) and len(S) == 3*(k-1) and len(T) == 2*k,
            "residue counts")
    require(all(neighbours(q, n, u) <= T for u in S), "unaccounted neighbour")
    if k >= 3:
        require(len(S) >= len(T) and len(S | T) < (q+1)*n, "capacity obstruction")
        return
    # Replay only forced edges; no search or assumption about a candidate tour.
    forced = defaultdict(set)
    def force_two(u, options):
        require(len(options) == 2, "not two forced options")
        for v in options:
            forced[u].add(v)
            forced[v].add(u)
    for j in (0, 4):
        for y in (1, 3):
            u = (y, r+j*q)
            force_two(u, neighbours(q, n, u))
    saturated = {v for v, nb in forced.items() if len(nb) == 2}
    for y in (1, 3):
        u = (y, r+2*q)
        force_two(u, neighbours(q, n, u) - saturated)
    connected_cycle(forced)
    require(len(forced) == 12 < 5*n, "not a proper forced 12-cycle")


def rejects(f, *args):
    try:
        f(*args)
    except Invalid:
        return
    raise Invalid("negative control was accepted")


def main():
    check_local()
    count = 0
    for k in range(2, 21):
        for n in range(8*k+2, 12*k, 2):
            verify_lower(k, n)
            count += 1
    for q in (4, 6, 8, 10, 12, 20, 50):
        check_board(q, build(q))
    rejects(local, "A", "D", 0)  # missing shift at the final seam
    rejects(verify_lower, 4, 48)  # obstruction must stop before width 6q
    rejects(build, 5)  # even-q pumping domain
    g = build(8)
    u = (0, 0)
    v = next(iter(g[u]))
    g[u].remove(v)
    g[v].remove(u)
    rejects(check_board, 8, g)
    g = defaultdict(set)
    for a, b, c in ((0, 1, 2), (3, 4, 5)):
        join(g, a, b); join(g, b, c); join(g, c, a)
    rejects(connected_cycle, g)  # two disjoint cycles have correct degrees
    print(f"[OK] Four local path certificates, 24-port cycle and C^2; "
          f"{count} subthreshold boards, 7 literal tours, 5 rejection controls.")


if __name__ == "__main__":
    main()
