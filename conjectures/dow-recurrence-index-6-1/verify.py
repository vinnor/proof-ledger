#!/usr/bin/env python3
"""Exact, standalone checks for Conjecture 6.1 (Python 3, stdlib only)."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, prod

TABLE = ((1, 8, 10), (4, 32, 56, 28), (4, 24, 50, 44, 14))
PUBLISHED = (12, 54, 140, 284, 500, 802, 1204)

def check(condition, message):
    if not condition:
        raise AssertionError(message)

def canonical(word):
    names = {}
    return tuple(names.setdefault(x, len(names) + 1) for x in word)

def pairings(positions):
    """All perfect matchings of a tuple of positions, with no duplicates."""
    if not positions:
        yield ()
        return
    a = positions[0]
    for j in range(1, len(positions)):
        b = positions[j]
        for tail in pairings(positions[1:j] + positions[j+1:]):
            yield ((a, b),) + tail

def dows(n):
    for pairs in pairings(tuple(range(2*n))):
        w = [0]*(2*n)
        for x, (i, j) in enumerate(pairs, 1):
            w[i] = w[j] = x
        yield tuple(w)

def pi_one(w):
    n = len(w)//2
    a, b = w[:n], w[n:]
    return n > 0 and len(set(a)) == n and (a == b or a == b[::-1])

def reductions(w):
    """Direct definition: every pair of disjoint equal/reversed intervals."""
    L = len(w)
    for k in range(1, L//2+1):
        for i in range(L-2*k+1):
            a = w[i:i+k]
            for j in range(i+k, L-k+1):
                b = w[j:j+k]
                if a == b or a == b[::-1]:
                    yield w[:i]+w[i+k:j]+w[j+k:]

@lru_cache(None)
def pi(w):
    if not w:
        return 0
    return 1+min(pi(canonical(v)) for v in reductions(w))

def insert_count(n):
    """Independent exhaustive two-step construction, not using the certificate."""
    result = set()
    for a in range(1, n):
        A = tuple(range(1, a+1))
        B = tuple(range(a+1, n+1))
        for w in {B+B, B+B[::-1]}:
            for second in {A, A[::-1]}:
                for i in range(len(w)+1):
                    for j in range(i, len(w)+1):
                        v = w[:i]+A+w[i:j]+second+w[j:]
                        if not pi_one(v):
                            result.add(canonical(v))
    return len(result)

def representative(s, types):
    """Types 0=singleton, 1=long repeat, 2=long return."""
    blocks = [( (x, 0), ) if t == 0 else ((x, 0), (x, 1))
              for x, t in enumerate(types, 1)]
    seen = set()
    w = []
    for x in s:
        b = blocks[x-1]
        w.extend(b[::-1] if x in seen and types[x-1] == 2 else b)
        seen.add(x)
    return tuple(w)

def bonds(w):
    """An adjacent distinct pair is a bond iff its mates are adjacent."""
    locations = {}
    for i, x in enumerate(w):
        locations.setdefault(x, []).append(i)
    check(all(len(p) == 2 for p in locations.values()), 'not a DOW')
    mate = {}
    for i, j in locations.values():
        mate[i], mate[j] = j, i
    return {frozenset((w[i], w[i+1])) for i in range(len(w)-1)
            if w[i] != w[i+1] and abs(mate[i]-mate[i+1]) == 1}

def certificate():
    rows = []
    for m in range(2, 5):
        row = [0]*(m+1)
        seen = set()
        for s in dows(m):
            check(s == canonical(s) and s not in seen, 'skeleton generation')
            seen.add(s)
            for types in product(range(3), repeat=m):
                w = representative(s, types)
                if any(a[0] != b[0] for a, b in map(tuple, bonds(w))):
                    continue
                if any(pi_one(tuple(y for y in w if y[0] != x))
                       for x in range(1, m+1)):
                    row[sum(t != 0 for t in types)] += 1
        check(len(seen) == prod(range(1, 2*m, 2)), 'skeleton total')
        rows.append(tuple(row))
    return tuple(rows)

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def count_table(n, table):
    return sum(c*(int(n == m) if k == 0 else choose(n-m-1, k-1))
               for m, row in enumerate(table, 2) for k, c in enumerate(row))

def polynomial(n):
    return Fraction(7*n**3 - 18*n**2 - 7*n + 30, 3)

def mul(a, b):
    out = [Fraction(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out

def polynomial_certificate(table):
    """For n>=5 all tops n-m-1 are nonnegative; verify coefficient identity."""
    result = [Fraction(0)]*4
    for m, row in enumerate(table, 2):
        for k, c in enumerate(row[1:], 1):
            p = [Fraction(c)]
            for j in range(k-1):
                p = mul(p, [Fraction(-m-1-j, j+1), Fraction(1, j+1)])
            for i, x in enumerate(p):
                result[i] += x
    check(result == [Fraction(10), Fraction(-7,3), Fraction(-6), Fraction(7,3)],
          'polynomial coefficient identity')

def main():
    # Complete brute force over all DOWs through size five, using literal reductions.
    check(pi(()) == 0, 'empty word')
    for n in range(1, 6):
        freq = Counter(pi(w) for w in dows(n))
        check(sum(freq.values()) == prod(range(1, 2*n, 2)), 'DOW count')
        if n == 3:
            check(freq == {1:2, 2:12, 3:1}, 'n=3 distribution')
            check({w for w in dows(3) if pi(w)==1} ==
                  {(1,2,3,1,2,3), (1,2,3,3,2,1)}, 'n=3 PI=1 words')
            check({w for w in dows(3) if pi(w)==3} == {(1,1,2,2,3,3)}, 'n=3 PI=3 word')
        if n >= 3:
            check(freq[2] == PUBLISHED[n-3], f'brute force n={n}')
    w = (1,2,2,3,4,3,4,1)
    v = (1,2,2,1)
    check(w[3:5] == w[5:7] == (3,4) and w[:3]+w[7:] == v, 'repeat 34')
    check(v[:2] == v[2:][::-1] == (1,2), 'return 12')
    check(v in set(reductions(w)) and () in set(reductions(v)) and pi(w)==2,
          'reduction example')
    table = certificate()
    check(table == TABLE, f'certificate mismatch: {table}')
    polynomial_certificate(table)
    for n in (3,4):
        check(count_table(n, table) == polynomial(n), f'boundary n={n}')
    for n, expected in enumerate(PUBLISHED, 3):
        check(insert_count(n) == expected == count_table(n, table) == polynomial(n),
              f'published n={n}')
    for n in range(10, 15):
        check(insert_count(n) == count_table(n, table) == polynomial(n), f'extra n={n}')
    print('Verified: all published examples; direct PI enumeration through n=5;')
    print('independent insertion counts for n=3..14; finite certificate (8,937 types);')
    print('exact polynomial identity and boundary cases. Table:', table)

if __name__ == '__main__':
    main()
