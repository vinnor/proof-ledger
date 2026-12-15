"""Xue–Zhong Conjecture 6.9: exact finite certificate.
Uses only the Python 3.12 standard library; no external data.
"""
from collections import Counter
from itertools import product


def check(condition):
    if not condition:
        raise AssertionError("failed certificate")


def dfa(start, alphabet, step, accept, trap):
    """Reachable deterministic automaton; refine by finality and successors."""
    names = [start]
    index = {start: 0}
    rows, good = [], set()
    for i, s in enumerate(names):                # includes appended states
        if accept(s):
            good.add(i)
        row = []
        for x in alphabet:
            t = step(s, x)
            if t not in index:
                index[t] = len(names)
                names.append(t)
            row.append(index[t])
        rows.append(row)

    part = [int(i in good) for i in range(len(rows))]
    while True:
        classes, new = {}, []
        for i, row in enumerate(rows):
            key = part[i], tuple(part[j] for j in row)
            new.append(classes.setdefault(key, len(classes)))
        if new == part:
            break
        part = new
    out = [None] * len(classes)
    for i, row in enumerate(rows):
        nxt = tuple(part[j] for j in row)
        check(out[part[i]] in (None, nxt))
        out[part[i]] = nxt
    ends = {part[i] for i in good}
    check(all((part[i] in ends) == (i in good) for i in range(len(rows))))
    sink = part[index[trap]]
    check(part[0] == 0 and sink not in ends and set(out[sink]) == {sink})
    print("dfa (raw, quotient, accepting)", len(rows), len(out), len(ends))
    return out, ends, sink


def full_dfa():
    def win_step(subset, x):
        return frozenset((b, (x-a-b-2*h) % 3, z+h)
                         for a, b, z in subset for h in range(2-z)
                         if x >= a+b+2*h)

    W, F, dead = dfa(frozenset({(0, 0, 0)}), range(10), win_step,
                     lambda s: (0, 0, 1) in s, frozenset())
    check((len(W), len(F)) == (56, 12))

    def full_step(s, x):
        if s is None:
            return None
        w, seen = s
        after = frozenset({W[w][x+1]} | {W[k][x] for k in seen})
        if dead in after:
            return None
        return W[w][x], after

    A, B, sink = dfa((0, frozenset()), range(9), full_step,
                     lambda s: s is not None and s[1] <= F, None)
    check((len(A), len(B)) == (917, 120))
    return A, B, sink


def graph():
    A, B, sink = full_dfa()
    # For suffix u, M[r] consists of states from which u leads into B.
    # rev[r] lists all (x,t) with M[r] = x-preimage of M[t].
    M = [frozenset(B)]
    index = {M[0]: 0}
    rev = [[]]
    for t, S in enumerate(M):
        for x in range(9):
            T = frozenset(i for i, row in enumerate(A) if row[x] in S)
            if T not in index:
                index[T] = len(M)
                rev.append([])
                M.append(T)
            rev[index[T]].append((x, t))
    check(len(M) == 917 and sum(map(len, M)) == 90629)

    vertices = [(0, r, sink, sink) for r, S in enumerate(M) if 0 in S]
    start = set(range(len(vertices)))
    index = {s: i for i, s in enumerate(vertices)}
    H, final = [], set()
    for i, (p, r, g, h) in enumerate(vertices):
        if r == 0:
            final.add(i)
        row = []
        for x, t in rev[r]:
            if x >= 3 and A[p][x-3] in M[t]:     # removable triplet
                continue
            if x >= 1:
                if A[h][x-1] in M[t]:            # removable sequence
                    continue
                dest = (A[p][x], t, A[p][x-1], A[g][x-1])
            else:
                dest = (A[p][0], t, sink, sink)
            if dest not in index:
                index[dest] = len(vertices)
                vertices.append(dest)
            row.append((x, index[dest]))
        H.append(row)
    print("reachable (vertices, edges, starts, finals)",
          len(H), sum(map(len, H)), len(start), len(final))
    check((len(H), sum(map(len, H)), len(start), len(final))
          == (87442, 166948, 120, 31))

    # Keep only vertices from which a final vertex is reachable.
    back = [[] for _ in H]
    for i, row in enumerate(H):
        for x, j in row:
            back[j].append(i)
    todo = list(final)
    useful = set(final)
    for j in todo:
        for i in back[j]:
            if i not in useful:
                useful.add(i)
                todo.append(i)
    G = {i: [(x, j) for x, j in H[i] if j in useful] for i in useful}
    start &= useful
    check((len(G), sum(map(len, G.values())), len(start)) == (27801, 59384, 29))
    print("trimmed", len(G), sum(map(len, G.values())), len(start), len(final))
    return G, start, final


def upper(G, start, final):
    d = {i: 0 for i in start}                   # missing = minus infinity
    maxima = []
    for k in range(29):
        if k == 22:
            old = d
        if k % 3 == 0 and k:
            maxima.append(max(d[i] for i in final if i in d))
        if k == 28:
            break
        new = {}
        for i, v in d.items():
            for x, j in G[i]:
                w = v + 2*x - 9
                if j not in new or w > new[j]:
                    new[j] = w
        d = new
    print("maxima, lengths 3,6,...,27:", maxima)
    check(maxima == [-13, -16, -19, -16, -19, -16, -19, -16, -19])
    check(d.keys() <= old.keys() and all(d[i] <= old[i] for i in d))
    check(len(d) == len(old) == 25639)
    print("D28 <= D22; strict at", sum(d[i] < old[i] for i in d), "vertices")


def lower(G, start, final):
    def advance(S, w):
        for x in w:
            S = {j for i in S for y, j in G[i] if y == x}
        return S

    for head, size in [((2, 4, 6, 3), 55), ((2, 4, 6, 3, 3, 5, 4), 32)]:
        S = advance(start, head)
        T = advance(S, (5, 4)*3)
        check(len(S) == size and len(T) == 15 and T == advance(T, (5, 4)*3))
        check(advance(S, (2, 2)) & final and advance(T, (2, 2)) & final)
        print("lower prefix", head, "sizes", len(S), len(T), "fixed")


def direct(N):
    """Independent small control: generate every winning word up to digit 9."""
    def shift(v, positions, delta):
        w = list(v)
        for i in positions:
            w[i] += delta
        return tuple(w)

    melds = [(i,)*3 for i in range(N)] + [(i, i+1, i+2) for i in range(N-2)]
    todo = [shift((0,)*N, (i, i), 1) for i in range(N)]
    wins = set(todo)
    for w in todo:
        for m in melds:
            u = shift(w, m, 1)
            if max(u) <= 9 and u not in wins:
                wins.add(u)
                todo.append(u)

    def full(w):
        return all(shift(w, (i,), 1) in wins for i in range(N))

    return {c for c in product(range(9), repeat=N) if sum(c) % 3 == 1 and full(c)
            and all(min(b := shift(c, m, -1)) < 0 or not full(b) for m in melds)}


def controls(G, start, final):
    def visit(i, word):
        if len(word) in (3, 6) and i in final:
            found[len(word)].append(word)
        if len(word) < 6:
            for x, j in G[i]:
                visit(j, word + (x,))

    found = {3: [], 6: []}
    for v in start:
        visit(v, ())
    for N, counts in [(3, {7: 6}), (6, {10: 8, 13: 42, 16: 34, 19: 4})]:
        words = found[N]
        check(len(words) == len(set(words)) and set(words) == direct(N))
        check(Counter(map(sum, words)) == counts)
        print("direct agreement length", N, "by digit sum", counts)
    check((3, 1, 3) in found[3] and (2, 4, 6, 3, 2, 2) in found[6])
    for bad in [(6, 1, 3), (4, 2, 4), (0, 0, 7)]:
        check(bad not in found[3])  # triplet, sequence, not full respectively


if __name__ == "__main__":
    data = graph()
    upper(*data)
    lower(*data)
    controls(*data)
    print("PASS")
