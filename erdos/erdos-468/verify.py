"""
Exact rational (zero floating-point) verification of Theorem 3(b):
    limsup_{X -> infty} (1/X) sum_{n <= X} A(n) <= B < 1.

All bounds are computed in exact integer / Fraction arithmetic. Whenever a
rational x = p/q is rounded to denominator D = 10^15, we use exact integer
floor (p*D // q)/D for lower bounds and exact integer ceiling
(-((-p*D) // q))/D for upper bounds, so every inequality holds unconditionally.
"""

from fractions import Fraction
import math

D = 10**15  # exact rational rounding grid (zero floats used in proof)


def flr(fr: Fraction) -> Fraction:
    """Exact rational lower bound on denominator D: flr(fr) <= fr."""
    n = (fr.numerator * D) // fr.denominator
    res = Fraction(n, D)
    assert res <= fr
    return res


def cil(fr: Fraction) -> Fraction:
    """Exact rational upper bound on denominator D: cil(fr) >= fr."""
    n = -((-fr.numerator * D) // fr.denominator)
    res = Fraction(n, D)
    assert res >= fr
    return res


def certify_zeta_bounds(N: int = 2000):
    """
    Certify exact rational bounds for zeta(2) and zeta(3) via the integral test:
        sum_{k=1}^N k^{-s} + (N+1)^{1-s}/(s-1) < zeta(s) < sum_{k=1}^N k^{-s} + N^{1-s}/(s-1).
    """
    s2_lo = Fraction(0)
    s2_hi = Fraction(0)
    s3_lo = Fraction(0)
    s3_hi = Fraction(0)
    for k in range(1, N + 1):
        t2 = Fraction(1, k * k)
        t3 = Fraction(1, k * k * k)
        s2_lo += flr(t2)
        s2_hi += cil(t2)
        s3_lo += flr(t3)
        s3_hi += cil(t3)
    z2_lo = flr(s2_lo + Fraction(1, N + 1))
    z2_hi = cil(s2_hi + Fraction(1, N))
    z3_lo = flr(s3_lo + Fraction(1, 2 * (N + 1) * (N + 1)))
    z3_hi = cil(s3_hi + Fraction(1, 2 * N * N))
    assert z2_lo < z2_hi and z3_lo < z3_hi
    return z2_lo, z2_hi, z3_lo, z3_hi


def factor_primes(n: int):
    ps = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        ps.append(n)
    return ps


def divisors(n: int):
    ds = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
        d += 1
    ds.sort()
    return ds


def vp(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def sum_d0_lower(m0: int, Dmin: int, z2_lo: Fraction) -> Fraction:
    """
    Certified rational LOWER bound on
        sum_{d0 >= Dmin, gcd(d0, 6)=1} 1 / (d0 * lcm(m0, d0))
    for gcd(m0, 6) = 1.
    """
    total = Fraction(0)
    for g in divisors(m0):
        q = m0 // g
        ps = [2, 3] + factor_primes(q)
        prod = Fraction(1)
        for p in ps:
            prod *= Fraction(p * p - 1, p * p)
        lim = (Dmin + g - 1) // g
        sub_hi = Fraction(0)
        for x in range(1, lim):
            if math.gcd(x, 6 * q) == 1:
                sub_hi += cil(Fraction(1, x * x))
        term = Fraction(1, m0 * g) * (prod * z2_lo - sub_hi)
        total += flr(term)
    return total


def certify_E1_upper_bounds(M0: int, z2_lo: Fraction, z2_hi: Fraction):
    """
    Certify exact rational upper bounds U_S >= E_1(S) for S in {(0,0),(0,1),(1,0),(1,1)}.
    Uses exact closed-form d-summation for 2 <= m <= M0 to get lower bounds L_S <= E_1(S),
    and then U_S = z2_hi - sum_{S' != S} L_{S'} (exact since sum_S E_1(S) = zeta(2) and E_1(S) >= 0).
    """
    L = {(0, 0): Fraction(0), (0, 1): Fraction(0), (1, 0): Fraction(0), (1, 1): Fraction(0)}
    for m in range(2, M0 + 1):
        m2 = vp(m, 2)
        m3 = vp(m, 3)
        m0 = m // ((1 << m2) * (3**m3))
        k2 = 0
        while (1 << (k2 + 1)) < m:
            k2 += 1
        k3 = 0
        while 3 ** (k3 + 1) < m:
            k3 += 1

        # Exact rational states for a2 = v_2(d)
        a2_states = []
        for a2 in range(k2 + 1):
            l2 = max(m2, a2)
            w2 = Fraction(1, 1 << (a2 + l2))
            p2_gt = Fraction(1) - Fraction(1, 1 << (k2 + 1 - l2))
            a2_states.append((1 << a2, w2, Fraction(1) - p2_gt, p2_gt))
        # Tail a2 >= k2 + 1: 2^{a2} >= m, max(m2, a2) = a2 > k2, p2_le = 1, p2_gt = 0
        a2_states.append((m, Fraction(4, 3 * (4 ** (k2 + 1))), Fraction(1), Fraction(0)))

        # Exact rational states for a3 = v_3(d)
        a3_states = []
        for a3 in range(k3 + 1):
            l3 = max(m3, a3)
            w3 = Fraction(1, 3 ** (a3 + l3))
            p3_gt = Fraction(1) - Fraction(1, 3 ** (k3 + 1 - l3))
            a3_states.append((3**a3, w3, Fraction(1) - p3_gt, p3_gt))
        a3_states.append((m, Fraction(9, 8 * (9 ** (k3 + 1))), Fraction(1), Fraction(0)))

        cache = {}
        for v2, w2, p2_le, p2_gt in a2_states:
            for v3, w3, p3_le, p3_gt in a3_states:
                prod23 = v2 * v3
                Dmin = 1 if prod23 >= m else (m + prod23 - 1) // prod23
                if Dmin not in cache:
                    cache[Dmin] = sum_d0_lower(m0, Dmin, z2_lo)
                val_lo = cache[Dmin]
                assert val_lo >= 0
                w = w2 * w3
                for b2, p2 in ((0, p2_le), (1, p2_gt)):
                    if p2 == 0:
                        continue
                    for b3, p3 in ((0, p3_le), (1, p3_gt)):
                        if p3 == 0:
                            continue
                        L[(b2, b3)] += flr(w * p2 * p3 * val_lo)

    tot_lo = sum(L.values())
    assert tot_lo <= z2_hi
    U = {S: cil(z2_hi - (tot_lo - L[S])) for S in L}
    return L, U


def certify_theorem3b(primes, Acut: int, M0: int, t_dict):
    # Verify monotonicity of thresholds: t00 >= t01, t10 >= t11
    assert t_dict[(0, 0)] >= t_dict[(0, 1)] >= t_dict[(1, 1)] > 0
    assert t_dict[(0, 0)] >= t_dict[(1, 0)] >= t_dict[(1, 1)] > 0

    z2_lo, z2_hi, z3_lo, z3_hi = certify_zeta_bounds(2000)
    print(f"Certified zeta(2) in [{float(z2_lo):.10f}, {float(z2_hi):.10f}]")
    print(f"Certified zeta(3) in [{float(z3_lo):.10f}, {float(z3_hi):.10f}]")

    L_E1, U_E1 = certify_E1_upper_bounds(M0, z2_lo, z2_hi)
    tail_hi = z2_hi - sum(L_E1.values())
    print(f"Certified E1 upper bounds (M0={M0}, tail <= {float(tail_hi):.6f}):")
    for S in ((0, 0), (0, 1), (1, 0), (1, 1)):
        print(f"  S={S}: L={float(L_E1[S]):.6f}, U={float(U_E1[S]):.6f}")

    P = 1
    phi_over_P = Fraction(1)
    prod_p2 = Fraction(1)
    prod_Ep2_inv = Fraction(1)
    for p in primes:
        P *= p
        phi_over_P *= Fraction(p - 1, p)
        prod_p2 *= Fraction(p * p - 1, p * p)
        # E_p^(2) = (1 + p^{-2}) / ((1 - p^{-2})(1 - p^{-3}))
        Ep2 = Fraction(p * p + 1, p * p) / (Fraction(p * p - 1, p * p) * Fraction(p**3 - 1, p**3))
        # Verify E_p^(2) algebraically against direct geometric series formula:
        t1 = Fraction(p, p - 1)
        t2 = Fraction(-2, p) * Fraction(p * p, p * p - 1)
        t3 = Fraction(1, p * p) * Fraction(p**3, p**3 - 1)
        Ep2_direct = (t1 + t2 + t3) * Fraction(p, p - 1)
        assert Ep2 == Ep2_direct
        prod_Ep2_inv /= Ep2

    mu_lo = flr(z2_lo * prod_p2 - Fraction(1))
    mu_hi = cil(z2_hi * prod_p2 - Fraction(1))
    E_sig2_hi = cil(Fraction(5, 2) * z3_hi * prod_Ep2_inv)
    v2_hi = cil(E_sig2_hi - Fraction(1) - Fraction(2) * mu_lo)
    assert mu_lo > 0 and v2_hi > 0
    print(f"P={P}, phi(P)/P={phi_over_P}, mu_P in [{float(mu_lo):.8f}, {float(mu_hi):.8f}], v2_P <= {float(v2_hi):.8f}")

    # Generate all P-smooth a0 <= Acut
    smooth = [1]
    for p in primes:
        new_s = []
        for x in smooth:
            v = x
            while v <= Acut:
                new_s.append(v)
                v *= p
        smooth = new_s
    smooth.sort()
    print(f"Number of P-smooth integers a0 <= {Acut}: {len(smooth)}")

    # Certified UPPER bound on prefix sums pref[k] = sum_{1 < d2 <= k, gcd(d2, P)=1} 1/d2^2
    # (Using upper bound on pref gives certified LOWER bound on mu_P - pref!)
    pref_hi = [Fraction(0)] * (Acut + 2)
    for d2 in range(2, Acut + 2):
        if math.gcd(d2, P) == 1:
            pref_hi[d2] = cil(pref_hi[d2 - 1] + Fraction(1, d2 * d2))
        else:
            pref_hi[d2] = pref_hi[d2 - 1]

    head_val_hi = {(0, 0): Fraction(0), (0, 1): Fraction(0), (1, 0): Fraction(0), (1, 1): Fraction(0)}
    head_ex_lo = {(0, 0): Fraction(0), (0, 1): Fraction(0), (1, 0): Fraction(0), (1, 1): Fraction(0)}
    head_cnt = {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 0}

    for a0 in smooth:
        ds = divisors(a0)
        inv_ds = [Fraction(1, d) for d in ds]
        B_hi = cil(sum(inv_ds))  # exact sigma(a0)/a0 rounded up
        B_exact = sum(inv_ds)
        v2_pow = 1 << vp(a0, 2)
        v3_pow = 3 ** vp(a0, 3)

        # Suffix sums X_m(a0)
        suf = Fraction(0)
        for idx in range(len(ds) - 1, -1, -1):
            m = ds[idx]
            suf += inv_ds[idx]
            if m == 1:
                continue
            A_exact = suf
            S = (1 if m > v2_pow else 0, 1 if m > v3_pow else 0)
            t = t_dict[S]

            # Certified UPPER bound b_hi on E_y[max(0, 1 - t / X_m(a0 * r0))]
            if A_exact >= t:
                b_hi = cil(Fraction(1) - t / (A_exact + B_exact * mu_hi))
            else:
                b1 = cil((B_exact * mu_hi) / (t + B_exact * mu_hi))
                b2 = cil((B_exact * B_exact * v2_hi) / (Fraction(4) * t * (t - A_exact)))
                b_hi = b1 if b1 < b2 else b2

            # Certified LOWER bound ex_lo on E_infty[X_m(a0 * r)]
            ex_lo = flr(A_exact * (Fraction(1) + mu_lo))
            for idx1 in range(idx):
                d1 = ds[idx1]
                lim = (m + d1 - 1) // d1
                rem_lo = mu_lo - pref_hi[lim - 1]
                if rem_lo > 0:
                    ex_lo += flr(inv_ds[idx1] * rem_lo)

            # Include (a0, m) in head H_S iff b_hi < ex_lo / (4*t)
            if b_hi * Fraction(4) * t < ex_lo:
                head_val_hi[S] += cil(Fraction(1, a0) * b_hi)
                head_ex_lo[S] += flr(Fraction(1, a0) * ex_lo)
                head_cnt[S] += 1

    weights = {(0, 0): Fraction(1, 6), (0, 1): Fraction(2, 6), (1, 0): Fraction(1, 6), (1, 1): Fraction(2, 6)}
    total_hi = Fraction(0)
    print("\nRegion-by-region certified exact rational breakdown:")
    for S in ((0, 0), (0, 1), (1, 0), (1, 1)):
        t = t_dict[S]
        rem_E1_hi = U_E1[S] - phi_over_P * head_ex_lo[S]
        assert rem_E1_hi >= 0, f"Negative remainder in {S}: {rem_E1_hi}"
        contrib_S = cil(weights[S] * t + phi_over_P * head_val_hi[S] + rem_E1_hi / (Fraction(4) * t))
        total_hi += contrib_S
        print(
            f"  S={S} (w={weights[S]}, t={t}, |H_S|={head_cnt[S]:4d}): "
            f"w*t={float(weights[S]*t):.6f}, head={float(phi_over_P*head_val_hi[S]):.6f}, "
            f"tail={float(rem_E1_hi/(4*t)):.6f}, sum={float(contrib_S):.6f}"
        )

    print(f"\nCERTIFIED EXACT RATIONAL UPPER BOUND:")
    print(f"  total_hi = {total_hi}")
    print(f"  float    = {float(total_hi):.12f}")
    assert total_hi < Fraction(1), f"FAILED to beat 1: {float(total_hi)}"
    gap = Fraction(1) - total_hi
    print(f"  PROVED STRICTLY < 1!  1 - total_hi = {float(gap):.12f} > {float(gap):.4f}")
    return total_hi


if __name__ == "__main__":
    t_dict = {
        (0, 0): Fraction(1, 1),
        (0, 1): Fraction(3, 4),
        (1, 0): Fraction(13, 20),
        (1, 1): Fraction(12, 25),
    }
    certify_theorem3b([2, 3, 5, 7, 11, 13], Acut=3000, M0=600, t_dict=t_dict)
