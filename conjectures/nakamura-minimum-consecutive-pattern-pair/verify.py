"""Exact finite verification for Nakamura, Conjecture 4. Standard Python 3.8+."""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rejects(test):
    try:
        test()
    except ValueError:
        return
    raise RuntimeError("negative control unexpectedly accepted")


def reduced(word):
    rank = {value: i for i, value in enumerate(sorted(word), 1)}
    return tuple(rank[value] for value in word)


X, Y, Z = (tuple(map(int, s)) for s in ("123465", "123564", "134265"))
B, D = (X, Y), (X, Z)


def one_pivot_count(family):
    require(len(family) == len(set(family)) == 2, "not a two-element set")
    for p, q in product(family, repeat=2):
        require(sorted(p) == list(range(1, 7)) and p[0] == 1, "wrong shape")
        for length in range(2, 6):
            require(reduced(p[-length:]) != reduced(q[:length]), "long overlap")
    double_hits = sum(comb(11-p[-1], 6-p[-1]) for p, _ in product(family, repeat=2))
    singles = 12 * (factorial(11) // factorial(6))
    return {0: factorial(11) - singles + double_hits,
            1: singles - 2 * double_hits, 2: double_hits}


def dp(family, n):
    # A state keeps the last <=5 ranks IN THE WHOLE PREFIX, plus the
    # accumulated number of hits. Deleting the last rank inverts an append.
    # A six-window has pattern p iff its indices in increasing-value order
    # equal the inverse of p. No overlap test or pivot formula is used.
    orders = {tuple(sorted(range(6), key=p.__getitem__)) for p in family}
    states = {((), 0): 1}
    for m in range(n):
        nxt = Counter()
        for (tail, hits), count in states.items():
            for r in range(1, m+2):
                word = tuple(a + (a >= r) for a in tail) + (r,)
                hit = len(word) == 6 and tuple(sorted(range(6), key=word.__getitem__)) in orders
                nxt[word[-5:], hits + hit] += count
        states = nxt
        require(sum(states.values()) == factorial(m+1), "lost a host")
    hist = Counter()
    for (_, hits), count in states.items():
        hist[hits] += count
    return dict(hist)


def direct(family, n):
    return Counter(sum(reduced(host[s:s+6]) in family for s in range(n-5))
                   for host in permutations(range(1, n+1)))


def refutation(a, b):
    require(a[0] > b[0], "not a strict reversal of the proposed minimum")


def main():
    targets = ({0: 39251574, 1: 665172, 2: 54},
               {0: 39251544, 1: 665232, 2: 24})
    data = []
    for name, family, target in zip(("B", "D"), (B, D), targets):
        for n in (5, 6, 7):
            require(dp(family, n) == direct(family, n), "small brute-force check")
        actual = dp(family, 11)
        require(actual == one_pivot_count(family) == target, "histogram mismatch")
        data.append(actual)
        print(name, sorted(actual.items()))
    refutation(*data)
    rejects(lambda: one_pivot_count((Y, Z)))  # Y -> Z has length-four overlap.
    rejects(lambda: one_pivot_count((X, X)))  # Not two distinct patterns.
    rejects(lambda: refutation(data[1], data[0]))
    rejects(lambda: refutation(data[0], data[0]))
    print("[OK] Exact gap 30; rank-insertion, enumeration and negative controls passed.")


if __name__ == "__main__":
    main()
