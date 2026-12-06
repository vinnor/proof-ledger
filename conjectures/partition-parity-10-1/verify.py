#!/usr/bin/env python3
"""
Independent exact-arithmetic verification of Conjecture 10.1 from
Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1):

  Part 1 (Convention BW): q_{od}^{eu,(BW)}(n) > q_{ed}^{ou,(BW)}(n) for all even n > 6.
  Part 2 (Convention A):  q_{ed}^{ou,(A)}(n)  > q_{od}^{eu,(A)}(n)  for all odd  n > 15.

Uses pure exact integer arithmetic (int / fractions.Fraction).
"""

from fractions import Fraction
import math


# ---------------------------------------------------------------------------
# 1. Direct brute-force partition enumeration (independent of q-series)
# ---------------------------------------------------------------------------

def partitions_ge2(n: int, max_part: int | None = None):
    """Yield all non-increasing partitions of n into parts >= 2."""
    if n == 0:
        yield ()
        return
    if max_part is None or max_part > n:
        max_part = n
    for p in range(max_part, 1, -1):
        for rest in partitions_ge2(n - p, p):
            yield (p,) + rest


def is_q_od_eu(part: tuple[int, ...], require_odd: bool) -> bool:
    odds = [x for x in part if x % 2 == 1]
    evens = [x for x in part if x % 2 == 0]
    if require_odd and not odds:
        return False
    if len(odds) != len(set(odds)):
        return False
    if odds and evens and not (max(odds) < min(evens)):
        return False
    return True


def is_q_ed_ou(part: tuple[int, ...], require_even: bool) -> bool:
    odds = [x for x in part if x % 2 == 1]
    evens = [x for x in part if x % 2 == 0]
    if require_even and not evens:
        return False
    if len(evens) != len(set(evens)):
        return False
    if odds and evens and not (max(evens) < min(odds)):
        return False
    return True


def count_bruteforce(n: int) -> tuple[int, int, int, int]:
    """Return (qOdEuBW(n), qEdOuBW(n), qOdEuA(n), qEdOuA(n)) by direct enumeration."""
    od_bw = ed_bw = od_a = ed_a = 0
    for p in partitions_ge2(n):
        if is_q_od_eu(p, require_odd=False):
            od_bw += 1
        if is_q_ed_ou(p, require_even=False):
            ed_bw += 1
        if is_q_od_eu(p, require_odd=True):
            od_a += 1
        if is_q_ed_ou(p, require_even=True):
            ed_a += 1
    return od_bw, ed_bw, od_a, ed_a


# ---------------------------------------------------------------------------
# 2. Exact DP computation for larger n
# ---------------------------------------------------------------------------

def compute_counts_dp(Nmax: int) -> tuple[list[int], list[int], list[int], list[int]]:
    """
    Compute qOdEuBW(n), qEdOuBW(n), qOdEuA(n), qEdOuA(n) for 0 <= n <= Nmax
    using exact integer dynamic programming.
    """
    # Distinct odd parts >= 3, grouped by largest odd part <= 2*k+1
    # dp_od[n] = ways to form n using distinct odd parts >= 3
    # For separation, track exact largest odd part M (or 0 if no odd parts).
    od_by_max: dict[int, list[int]] = {0: [1] + [0] * Nmax}
    for v in range(3, Nmax + 1, 2):
        # New partitions whose largest odd part is v: add v to any partition with max odd < v
        new_row = [0] * (Nmax + 1)
        for prev_row in od_by_max.values():
            for s in range(Nmax - v + 1):
                if prev_row[s]:
                    new_row[s + v] += prev_row[s]
        od_by_max[v] = new_row

    # Unrestricted even parts >= L (L even, >= 2)
    def unres_even_ge(L: int) -> list[int]:
        dp = [0] * (Nmax + 1)
        dp[0] = 1
        for v in range(L, Nmax + 1, 2):
            for s in range(v, Nmax + 1):
                dp[s] += dp[s - v]
        return dp

    qOdEuBW = [0] * (Nmax + 1)
    qOdEuA = [0] * (Nmax + 1)
    for max_odd, od_row in od_by_max.items():
        min_even = 2 if max_odd == 0 else max_odd + 1
        ev_row = unres_even_ge(min_even)
        for s1 in range(Nmax + 1):
            c1 = od_row[s1]
            if not c1:
                continue
            for s2 in range(Nmax - s1 + 1):
                val = c1 * ev_row[s2]
                qOdEuBW[s1 + s2] += val
                if max_odd > 0:
                    qOdEuA[s1 + s2] += val

    # Distinct even parts >= 2, grouped by largest even part
    ed_by_max: dict[int, list[int]] = {0: [1] + [0] * Nmax}
    for v in range(2, Nmax + 1, 2):
        new_row = [0] * (Nmax + 1)
        for prev_row in ed_by_max.values():
            for s in range(Nmax - v + 1):
                if prev_row[s]:
                    new_row[s + v] += prev_row[s]
        ed_by_max[v] = new_row

    # Unrestricted odd parts >= L (L odd, >= 3)
    def unres_odd_ge(L: int) -> list[int]:
        dp = [0] * (Nmax + 1)
        dp[0] = 1
        for v in range(L, Nmax + 1, 2):
            for s in range(v, Nmax + 1):
                dp[s] += dp[s - v]
        return dp

    qEdOuBW = [0] * (Nmax + 1)
    qEdOuA = [0] * (Nmax + 1)
    for max_even, ed_row in ed_by_max.items():
        min_odd = 3 if max_even == 0 else max_even + 1
        od_row = unres_odd_ge(min_odd)
        for s1 in range(Nmax + 1):
            c1 = ed_row[s1]
            if not c1:
                continue
            for s2 in range(Nmax - s1 + 1):
                val = c1 * od_row[s2]
                qEdOuBW[s1 + s2] += val
                if max_even > 0:
                    qEdOuA[s1 + s2] += val

    return qOdEuBW, qEdOuBW, qOdEuA, qEdOuA


# ---------------------------------------------------------------------------
# 3. Verification of intermediate proof bounds
# ---------------------------------------------------------------------------

def build_pLe(K: int, M: int) -> list[list[int]]:
    pLe = [[0] * (M + 1) for _ in range(K + 1)]
    pLe[0][0] = 1
    for k in range(1, K + 1):
        for n in range(M + 1):
            pLe[k][n] = pLe[k - 1][n] + (pLe[k][n - k] if n >= k else 0)
    return pLe


def pLeShift(pLe: list[list[int]], k: int, m: int, e: int) -> int:
    return pLe[k][m - e] if e <= m else 0


def main() -> None:
    # A. Check all 5 published examples from source.json via brute-force enumeration
    published = {
        "convBW_n6_boundary": (6, 3, 3, "BW"),
        "convBW_n8": (8, 6, 4, "BW"),
        "convBW_n10": (10, 8, 6, "BW"),
        "convA_n15_boundary": (15, 7, 8, "A"),
        "convA_n17": (17, 11, 9, "A"),
    }
    for name, (n, exp1, exp2, conv) in published.items():
        od_bw, ed_bw, od_a, ed_a = count_bruteforce(n)
        if conv == "BW":
            assert (od_bw, ed_bw) == (exp1, exp2), f"{name}: got {(od_bw, ed_bw)}, expected {(exp1, exp2)}"
        else:
            assert (ed_a, od_a) == (exp1, exp2), f"{name}: got {(ed_a, od_a)}, expected {(exp1, exp2)}"

    # B. Cross-check brute-force vs exact DP for all 0 <= n <= 30
    Nmax = 201
    qOdEuBW, qEdOuBW, qOdEuA, qEdOuA = compute_counts_dp(Nmax)
    for n in range(31):
        bf = count_bruteforce(n)
        dp = (qOdEuBW[n], qEdOuBW[n], qOdEuA[n], qEdOuA[n])
        assert bf == dp, f"Mismatch at n={n}: bf={bf}, dp={dp}"

    # C. Verify Part 1 (even n > 6) and Part 2 (odd n > 15) up to n = 201
    for n in range(8, Nmax + 1, 2):
        assert qOdEuBW[n] > qEdOuBW[n], f"Part 1 failed at n={n}"
    for n in range(17, Nmax + 1, 2):
        assert qEdOuA[n] > qOdEuA[n], f"Part 2 failed at n={n}"

    # D. Verify sharp boundary failures
    assert qOdEuBW[6] == qEdOuBW[6] == 3
    assert qEdOuA[15] == 7 and qOdEuA[15] == 8

    # E. Verify exact head dominance (23 <= M <= 2299) and asymptotic constant
    pLe_head = build_pLe(20, 2299)
    for M in range(23, 2300):
        lhs = sum(pLeShift(pLe_head, N, M, 2 * N) for N in range(1, 20))
        rhs = sum(pLeShift(pLe_head, 2 * j, M, 3 * j) for j in range(1, 11))
        assert lhs <= rhs, f"head_dom failed at M={M}: {lhs} > {rhs}"

    # Exact rational check of asymptotic constant for M >= 2300
    F20 = math.factorial(20) * math.factorial(19)
    B = 2452
    a_sum = 0
    for N in range(1, 20):
        q_N = Fraction(F20, math.factorial(N) * math.factorial(N - 1))
        assert q_N.denominator == 1
        a_N = (q_N.numerator + B ** (19 - N) - 1) // (B ** (19 - N))
        a_sum += a_N
    assert a_sum == 457
    assert Fraction(457 * 13 ** 18, 12 ** 18) <= 2270

    print("PASS: All 5 published examples verified by brute-force enumeration.")
    print("PASS: Brute-force and exact DP match for all 0 <= n <= 30.")
    print(f"PASS: Part 1 (qOdEuBW(n) > qEdOuBW(n)) verified for all even 8 <= n <= {Nmax - 1} (sharp boundary n=6: 3 = 3).")
    print(f"PASS: Part 2 (qEdOuA(n) > qOdEuA(n)) verified for all odd 17 <= n <= {Nmax} (sharp boundary n=15: 7 < 8).")
    print("PASS: Head dominance (23 <= M <= 2299) and exact rational asymptotic bound (457*(13/12)^18 <= 2270) verified.")


if __name__ == "__main__":
    main()
