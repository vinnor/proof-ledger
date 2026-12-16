"""Exact finite controls for the growing-defect comparison, not a proof by data."""

from collections import Counter
from fractions import Fraction as F
from math import comb, factorial

C = 10**6
J = 24


def plane(q, n):
    """Exhaust all operator words; canonicalize bottom-up by sibling sorting."""
    size = (q**n - 1) // (q - 1)

    def read(it, height):
        if height == 0:
            return (), 1
        op = next(it)
        children = [read(it, height - 1) for _ in range(q)]
        signature = op, tuple(sorted(sig for sig, _ in children))
        values = [v for _, v in children]
        return signature, (min(values) if op else sum(values))

    seen = {}
    for word in range(1 << size):
        signature, v = read(((word >> i) & 1 for i in range(size)), n)
        j, rem = divmod(q**n - v, q - 1)
        assert rem == 0 and seen.setdefault(signature, j) == j
    return Counter(seen.values()), 1 << size


def step(row, q, n):
    """All multiset sizes 0..q; row includes the unique zero child."""
    limit = len(row) - 1
    dp = {(0, 0): 1}
    for k, count in enumerate(row):
        if not count:
            continue
        new = Counter()
        for (r, j), w in dp.items():
            for m in range(q - r + 1):
                if j + k * m > limit:
                    break
                new[r + m, j + k * m] += w * comb(count + m - 1, m)
        dp = new
    out = [dp.get((q, j), 0) for j in range(limit + 1)]
    # Add minimum roots by the largest child defect.
    total = 0
    for k, count in enumerate(row):
        j = q**n + k
        if j > limit:
            break
        out[j] += comb(total + count + q - 1, q) - comb(total + q - 1, q)
        total += count
    return out


def euler():
    # Rank of the last letter in permutations ending with a rise.
    ranks = [1]
    c = [None, F(1), F(1)]
    for m in range(2, J + 1):
        ranks = [sum(ranks[::-1][:k]) for k in range(m)]
        c.append(F(sum(ranks), factorial(m)))
    assert [c[j] * factorial(j - 1) for j in range(1, 8)] == [1, 1, 1, 2, 5, 16, 61]
    for j in range(3, J + 1):
        p = [c[i] * c[j-i] / (2*(j-1)*c[j]) for i in range(1, j)]
        assert sum(p) == 1 and min(p) >= F(1, 2*(j-1))
        assert sum(x for i, x in enumerate(p, 1) if j <= 3*i <= 2*j) >= F(1, 6)
    return c


def check(row, n, c):
    assert row[:2] == [1, 1]
    shift = F(0)
    for j in range(2, J + 1):
        shift += F(C, j - 1)
        assert c[j] * max(n - shift, 0)**(j-1) <= row[j]
        assert row[j] <= c[j] * (n + shift)**(j-1)


def main():
    assert F(2824, C) < F(1, 108) and C >= 24
    c = euler()
    words = 0
    # q^5 > J, so the positive multiset recurrence beyond this depth
    # has no minimum roots up to J. Each j-th column there is a polynomial
    # of degree <=j-1: its difference has degree <=j-2 by induction over
    # smaller defects (at least two positive parts, binomial multiplicities).
    start, nbig = 5, 10**9
    for q, depth in [(2, 4), (3, 3), (4, 2), (5, 2)]:
        rows = [[1] + [0] * J]
        for n in range(1, start + J + 4):
            row = step(rows[-1], q, n-1)
            rows.append(row)
            check(row, n, c)
            if n <= depth:
                counts, number = plane(q, n)
                words += number
                assert max(counts) <= J
                assert row == [counts[j] for j in range(J + 1)]
        # Negative controls: dropping a minimum or a diagonal half fails.
        assert rows[2][q] == 2 != 1
        assert rows[2][q+1] == q
        assert rows[4][2] - rows[3][2] == 1 != F(1, 2)
        # Independent polynomial spot checks: recover every leading
        # coefficient and extrapolate to a depth with positive lower bounds.
        large = [1]
        for j in range(1, J + 1):
            values = [row[j] for row in rows[start:]]
            first = []
            for _ in range(j):
                first.append(values[0])
                values = [v-u for u, v in zip(values, values[1:])]
            assert not any(values)
            assert F(first[-1], factorial(j - 1)) == c[j]
            large.append(sum(a * comb(nbig - start, k) for k, a in enumerate(first)))
        check(large, nbig, c)
    print(f"PASS: {words} plane labelings; q=2..5, defects 1..{J}, "
          f"depths 1..{start + J + 3} and {nbig}; Euler splits and mutation controls.")


def census(q, n):
    # Orbits by closure under adjacent child transpositions, not signatures.
    m = (q**n - 1) // (q - 1)
    generators = []
    for i in range((q**(n-1)-1)//(q-1)):
        for a in range(q - 1):
            pairs = [(q*i+1+a, q*i+2+a)]
            for u, v in pairs:
                if q*u+1 < m:
                    pairs.extend((q*u+1+k, q*v+1+k) for k in range(q))
            assert all(v < m for u,v in pairs)
            generators.append(pairs)
    marked = bytearray(1 << m)
    answer = Counter()
    for root in range(len(marked)):
        if marked[root]:
            continue
        val = [1] * (q*m + 1)
        for i in reversed(range(m)):
            val[i] = (min if root >> i & 1 else sum)(val[q*i+1:q*i+1+q])
        j, rem = divmod(q**n-val[0], q-1)
        assert not rem
        answer[j] += 1
        marked[root] = 1
        orbit = [root]
        for w in orbit:
            for g in generators:
                z = w
                for u,v in g:
                    if ((w >> u) ^ (w >> v)) & 1:
                        z ^= (1 << u) | (1 << v)
                if not marked[z]:
                    marked[z] = 1
                    orbit.append(z)
    return answer


def cycle_index(q, n):
    # Symmetric powers via r h_r = sum_{s<=r} p_s h_{r-s}.
    A = Counter({0: 1})
    for level in range(n):
        msets = [Counter({0: 1})]
        for r in range(1, q+1):
            z = Counter()
            for s in range(1, r+1):
                for i, a in A.items():
                    for k, b in msets[r-s].items():
                        z[s*i+k] += a*b
            assert all(v % r == 0 for v in z.values())
            msets.append(Counter({k: v//r for k,v in z.items()}))
        nxt = msets[q]
        total = 0
        for j, a in sorted(A.items()):
            nxt[q**level+j] += comb(total+a+q-1, q)-comb(total+q-1, q)
            total += a
        A = nxt
    return A


def stress(J=60):
    # Euler numbers from cos(z) * E(z) = 1 + sin(z).
    E = [1]
    for m in range(1, J):
        E.append(((-1)**(m//2) if m % 2 else 0) -
                 sum((-1)**(k//2)*comb(m,k)*E[m-k] for k in range(2,m+1,2)))
    c = [None] + [F(x, factorial(i)) for i,x in enumerate(E)]
    h = [None, F(0)]
    for a in range(2, J+1):
        h.append(h[-1] + F(C, a-1))
    # Exact one-step inequalities at *extremal envelopes*, independent of
    # true A. Include all ordered higher splits even if q < j; charge 4^j
    # to min roots even if impossible. Check both signs near the cut.
    tests = 0
    for j in [3,4,5,6,7,8,10,11,12,15,21,32,45,J]:
        for n in {1, int(h[j])-1, int(h[j]), int(h[j])+1,
                  max(1, int(C*j-h[j])), max(1, int(C*j-h[j])+1), 10**16}:
            lo = [0]+[c[i]*max(n-h[i], 0)**(i-1) for i in range(1,j+1)]
            hi = [0]+[c[i]*(n+h[i])**(i-1) for i in range(1,j+1)]
            low = sum(lo[i]*lo[j-i] for i in range(1,j))/2
            assert lo[j] + low >= c[j]*max(n+1-h[j], 0)**(j-1)
            binary = sum(hi[i]*hi[j-i] for i in range(1,j))/2
            # coefficient of F^3/(1-F), F=sum hi[i] z^i, by compositions
            parts = [1]
            for k in range(1,j+1):
                parts.append(sum(hi[i]*parts[k-i] for i in range(1,k+1)))
            higher = parts[j]-hi[j]-2*binary
            extra = higher + 4**j + (hi[j//2]/2 if j%2 == 0 else 0)
            T = n+h[j]
            W = (j-1)*c[j]*T**(j-2)
            margin = W*min(F(1), C*j/T)/108
            assert 0 < extra < margin <= W-binary
            tests += 1
    return tests

def breaker_controls():
    # Two independent orbit realizations: explicit group generators
    # versus the cycle index of symmetric powers.
    for q, n, k in [(2, 4, 1806), (3, 3, 240), (4, 2, 10),
                    (8, 2, 18), (13, 2, 28)]:
        a = census(q, n)
        assert a == cycle_index(q, n) and sum(a.values()) == k
    print(f"PASS: 5 independent orbit histograms; {stress()} exact envelope tests.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    main()
    breaker_controls()
