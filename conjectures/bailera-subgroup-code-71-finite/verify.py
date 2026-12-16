"""Exact checks for the finite part of Bailera et al., Problem 7.1.
Run with Python 3.12+. No external inputs, dependencies, or floating point.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import factorial

I = tuple(range(16))
E = (0, I)
X = sum(1 << j for j in (0, 1, 4, 8, 12))
R = tuple((i + 4) % 16 for i in I)
T = tuple(4*(i//4) + (i + (1, -1, 0, 0)[i//4]) % 4 for i in I)


def check(test, msg):
    if not test:
        raise ValueError(msg)


def compose(p, q):
    return tuple(p[j] for j in q)


def act(p, x):
    return sum(1 << p[j] for j in I if (x >> j) & 1)


def lift(p, x):
    return x ^ act(p, x), p


def generate(gens):
    # Right multiplication by generators; in this finite group, positive
    # powers include inverses. Refuse any accidental larger subgroup.
    seen, todo = {E}, [E]
    while todo:
        a, p = todo.pop()
        for b, q in gens:
            z = a ^ act(p, b), compose(p, q)
            if z not in seen:
                seen.add(z)
                check(len(seen) <= 256, "order too large")
                todo.append(z)
    return seen


def word(x, r, t):
    return generate((lift(r, x), lift(t, x)))


def invset(group):
    return {p for _, p in group if p != I and compose(p, p) == I}


def permutation(k):
    # Deterministic variety only; no probabilistic premise.
    a = int.from_bytes(sha256(str(k).encode("ascii")).digest(), "big")
    pool, result = list(I), []
    while pool:
        a, i = divmod(a, len(pool))
        result.append(pool.pop(i))
    return tuple(result)


def main():
    base = word(X, R, T)
    check(len(base) == len({a for a, p in base}) == 256, "bad base word")
    check(all(lift(p, X) == (a, p) for a, p in base), "lift")
    bad = word(X ^ 2, R, T)  # No distinguished block: R fixes this seed.
    check(len(bad) == 256 and len({a for a, p in bad}) < 256, "seed control")
    inv = invset(base)
    counts = Counter(sum(p[i] != i for i in I)//2 for p in inv)
    check(counts == {4: 6, 8: 17}, "involution types")
    sizes = {j: factorial(16)//(2**j * factorial(j) * factorial(16-2*j))
             for j in counts}
    check(sizes == {4: 1351350, 8: 2027025}, "class sizes")
    p_bound = sum(Fraction(counts[j]**2, sizes[j]) for j in counts)
    check(p_bound == Fraction(49, 289575) and
          5909*p_bound < 1 <= 5910*p_bound, "greedy bound")

    # Construct a reproducible family. Test every permutation involution
    # for the entire packing. Additionally multiply out the first 258
    # subgroups in the actual semidirect product, comparing all elements.
    used, elements = set(), set()
    n = 0
    for k in range(30000):
        s = permutation(k)
        si = tuple(s.index(i) for i in I)

        def conj(p):
            return compose(compose(s, p), si)

        new = {conj(p) for p in inv}
        check(len(new) == 23 and I not in new, "conjugation")
        if not new.isdisjoint(used):
            continue
        if n < 258:
            group = word(act(s, X), conj(R), conj(T))
            check(len(group) == len({a for a, p in group}) == 256, "word")
            check(invset(group) == new, "conjugated involutions")
            check(group & elements == ({E} if n else set()), "intersection")
            elements.update(group)
        used.update(new)
        n += 1
        if n == 5910:
            break
    check(n == 5910 and len(used) == n*23, "packing")
    check(len(elements) == 258*255+1, "full check")
    print("Exact bound:", p_bound, "Packing:", n, "Trials:", k+1)
    print("Permutation involutions:", len(used), "Full 258 union:", len(elements))


if __name__ == "__main__":
    main()
