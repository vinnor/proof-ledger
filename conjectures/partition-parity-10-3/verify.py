#!/usr/bin/env python3
"""
Independent exact-arithmetic verification for Conjecture 10.3 of
Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1):
  1. Convention (A): q_{eu}^{od}(n) > 5 * q_{od}^{eu}(n) for all even n >= 2.
  2. Convention (BW): p_{ou}^{ed}(n) > 2 * p_{ed}^{ou}(n) for n = 23 and all n >= 25.

Uses exact integer arithmetic (`int`) only. Independently checks:
  - Brute-force partition enumeration on small n (including n = 8, 12, 23, 24).
  - Exact dynamic programming up to n = 300 (Conv A) and n = 250 (Conv BW).
  - All published examples and the sharp boundary failure at n = 24.
  - Both combinatorial bounds (Q1, N2) and both finite 2-term sweep certificates.
"""

from typing import List, Tuple


def enum_partitions(n: int, max_part: int | None = None) -> List[Tuple[int, ...]]:
    """Exact brute-force enumeration of all partitions of n (non-increasing)."""
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    res: List[Tuple[int, ...]] = []
    for first in range(min(n, max_part), 0, -1):
        for tail in enum_partitions(n - first, first):
            res.append((first,) + tail)
    return res


def in_separated_class(
    lam: Tuple[int, ...],
    sub_even: bool,
    sub_distinct: bool,
    sup_even: bool,
    sup_distinct: bool,
    min_part: int,
    req_sub_nonempty: bool,
) -> bool:
    if any(x < min_part for x in lam):
        return False
    sub = [x for x in lam if (x % 2 == 0) == sub_even]
    sup = [x for x in lam if (x % 2 == 0) == sup_even]
    if req_sub_nonempty and not sub:
        return False
    if sub and sup and not (min(sup) > max(sub)):
        return False
    if sub_distinct and len(sub) != len(set(sub)):
        return False
    if sup_distinct and len(sup) != len(set(sup)):
        return False
    return True


def dp_separated(
    N: int,
    sub_even: bool,
    sub_distinct: bool,
    sup_distinct: bool,
    min_part: int,
    req_sub_nonempty: bool,
) -> List[int]:
    """Exact O(N^2) dynamic programming for Andrews separated-parity families."""
    sub_dp = [0] * (N + 1)
    sub_dp[0] = 1
    tot_dp = [0] * (N + 1)
    if not req_sub_nonempty:
        tot_dp[0] = 1

    for d in range(min_part, N + 1):
        if (d % 2 == 0) == sub_even:
            if sub_distinct:
                # New pure-sub partitions with max part d come from old sub_dp shifted by d
                for s in range(N, d - 1, -1):
                    tot_dp[s] += sub_dp[s - d]
                    sub_dp[s] += sub_dp[s - d]
            else:
                for s in range(d, N + 1):
                    sub_dp[s] += sub_dp[s - d]
                for s in range(d, N + 1):
                    tot_dp[s] += sub_dp[s - d]
        else:
            if sup_distinct:
                for s in range(N, d - 1, -1):
                    tot_dp[s] += tot_dp[s - d]
            else:
                for s in range(d, N + 1):
                    tot_dp[s] += tot_dp[s - d]
    return tot_dp


def div_1_minus_qd(seq: List[int], d: int) -> List[int]:
    out = seq[:]
    for i in range(d, len(out)):
        out[i] += out[i - d]
    return out


def verify_sweep_certificate(
    name: str,
    Q: List[int],
    steps: List[Tuple[int, int]],
    d_step: int,
    L_tail: int,
    U: int,
) -> None:
    N = U + L_tail + 1
    seq = Q + [0] * (N - len(Q))
    for d, M in steps:
        seq = div_1_minus_qd(seq, d)
        assert all(seq[M + k] > 0 for k in range(d)), f"{name}: window failed at (d={d}, M={M})"
    M_last = steps[-1][1]
    assert M_last <= N, f"{name}: M_last={M_last} > N={N}"

    # Greedy 2-term sweep
    c = seq[:]
    a = [0] * (U + 1)
    for j in range(U + 1):
        if c[j] < 0:
            amt = -c[j]
            a[j] = amt
            c[j] = 0
            if j + d_step < N:
                c[j + d_step] -= amt
            if j + L_tail < N:
                c[j + L_tail] -= amt

    # Independently recompute t[j] = seq[j] + a[j] - a[j-d_step] - a[j-L_tail]
    for j in range(N):
        aj = a[j] if j <= U else 0
        ad = a[j - d_step] if (j >= d_step and j - d_step <= U) else 0
        aL = a[j - L_tail] if (j >= L_tail and j - L_tail <= U) else 0
        tj = seq[j] + aj - ad - aL
        assert tj == c[j]
        if j <= U:
            assert tj >= 0, f"{name}: t[{j}] = {tj} < 0"
        else:
            assert tj > 0, f"{name}: t[{j}] = {tj} <= 0"


def main() -> None:
    # 1. Cross-check DP against brute-force enumeration up to n = 24
    N_brute = 24
    q_eu_od_dp = dp_separated(300, True, False, True, 2, False)
    q_od_eu_dp = dp_separated(300, False, True, False, 2, True)
    p_ou_ed_dp = dp_separated(250, False, False, True, 1, False)
    p_ed_ou_dp = dp_separated(250, True, True, False, 1, False)

    for n in range(1, N_brute + 1):
        parts = enum_partitions(n)
        c1 = sum(1 for lam in parts if in_separated_class(lam, True, False, False, True, 2, False))
        c2 = sum(1 for lam in parts if in_separated_class(lam, False, True, True, False, 2, True))
        c3 = sum(1 for lam in parts if in_separated_class(lam, False, False, True, True, 1, False))
        c4 = sum(1 for lam in parts if in_separated_class(lam, True, True, False, False, 1, False))
        assert c1 == q_eu_od_dp[n], f"q_eu_od mismatch at n={n}"
        assert c2 == q_od_eu_dp[n], f"q_od_eu mismatch at n={n}"
        assert c3 == p_ou_ed_dp[n], f"p_ou_ed mismatch at n={n}"
        assert c4 == p_ed_ou_dp[n], f"p_ed_ou mismatch at n={n}"

    # 2. Check all 4 published examples from source.json
    assert q_eu_od_dp[8] == 6 and q_od_eu_dp[8] == 1 and 6 > 5 * 1
    assert q_eu_od_dp[12] == 15 and q_od_eu_dp[12] == 2 and 15 > 5 * 2
    assert p_ou_ed_dp[23] == 266 and p_ed_ou_dp[23] == 132 and 266 > 2 * 132
    assert p_ou_ed_dp[24] == 320 and p_ed_ou_dp[24] == 161 and 320 <= 2 * 161

    # 3. Exhaustive range checks
    for n in range(2, 301, 2):
        assert q_eu_od_dp[n] > 5 * q_od_eu_dp[n], f"Conv (A) failed at n={n}"
    fails_bw = [n for n in range(1, 251) if not (p_ou_ed_dp[n] > 2 * p_ed_ou_dp[n])]
    assert fails_bw == list(range(1, 23)) + [24], f"Unexpected Conv (BW) failures: {fails_bw}"

    # 4. Verify both finite 2-term sweep certificates
    Q1 = [1, -5, -5, 0, 1, 5, 5, 0, 5, 5, 5, 5, -5, -5, -5, -5, -5, -5, 0, 0, 5, 5]
    steps1 = [(1, 22), (2, 22), (3, 22), (4, 22), (5, 23), (6, 27), (7, 32),
              (8, 36), (9, 39), (10, 42), (11, 45), (12, 48), (13, 51), (14, 53)]
    verify_sweep_certificate("Inequality 1 (Conv A)", Q1, steps1, d_step=1, L_tail=15, U=123)

    N2 = [-1, -2, -1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]
    steps2 = [(2, 22), (3, 22), (5, 27), (7, 36), (9, 44), (11, 51),
              (13, 57), (15, 63), (17, 69), (19, 74), (21, 78), (23, 82)]
    verify_sweep_certificate("Inequality 2 (Conv BW)", N2, steps2, d_step=2, L_tail=25, U=139)

    print("VERIFICATION PASSED:")
    print(f"  Brute-force vs DP exact match: n = 1..{N_brute}")
    print(f"  Published Conv (A) examples: n=8 ({q_eu_od_dp[8]} > 5*{q_od_eu_dp[8]}), n=12 ({q_eu_od_dp[12]} > 5*{q_od_eu_dp[12]})")
    print(f"  Published Conv (BW) examples: n=23 ({p_ou_ed_dp[23]} > 2*{p_ed_ou_dp[23]}), n=24 boundary ({p_ou_ed_dp[24]} <= 2*{p_ed_ou_dp[24]})")
    print("  Conv (A) inequality verified for all even n in [2, 300]")
    print("  Conv (BW) inequality verified for n = 23 and all n in [25, 250] (sharp failure at n = 24)")
    print("  Both finite 2-term sweep certificates verified: Ineq 1 (K=14, L=15, U=123), Ineq 2 (K=12, L=25, U=139)")


if __name__ == "__main__":
    main()
