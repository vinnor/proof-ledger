"""Exact rational (zero-floating-point) verification script for Linear Flatness of Zonotopes.

Pure Python 3 standard library (`fractions.Fraction`), zero external dependencies.

Verifies:
1. Exact 2D Lewis-frame checks (625 tanh cases + 81 sharper-map cases), negative coisometry
   control, and exact geometric torus-covering positive/negative controls.
2. Exact 3D and 4D asymmetric / unequal-weight Lewis-frame checks (using exact Fraction matrix
   inversion and exact Sylvester PSD checks) for:
     - sum_k D_k M D_k <= beta^2 J  (beta^2 = 1/2)
     - sum_k ||M D_k M||_F^2 <= sum_k tr(M^3 D_k M D_k) <= beta^2 tr(M^2)
     - tr(M^2) <= sum_i a_i / phi'(u_i^T g)^2
3. Exact rational enclosure for sqrt(3(1+e)/4) < 1.671.
4. Exact rational inequalities for the Beck-Everett Corollary 8 lower-bound supplement (> d/20).
"""
from fractions import Fraction as F
from itertools import product
from math import factorial


# --- Exact n x n rational matrix utilities ---

def mat_zero(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def mat_eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c, A):
    return [[c * x for x in row] for row in A]


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_outer(u):
    n = len(u)
    return [[u[i] * u[j] for j in range(n)] for i in range(n)]


def mat_sum(mats, n):
    acc = mat_zero(n)
    for M in mats:
        acc = mat_add(acc, M)
    return acc


def mat_tr(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_frob_sq(A):
    return sum(x * x for row in A for x in row)


def mat_inv(A):
    n = len(A)
    aug = [A[i][:] + [F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        aug[col] = [x / p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def is_psd_exact(A):
    """Exact symmetric PSD test via LDL^T pivoting over Q."""
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    M = [row[:] for row in A]
    for k in range(n):
        # Find nonzero diagonal pivot >= k; if all remaining diagonal entries are 0,
        # the remaining submatrix must be identically zero for PSD.
        piv = None
        for r in range(k, n):
            if M[r][r] < 0:
                return False
            if M[r][r] > 0:
                piv = r
                break
        if piv is None:
            for r in range(k, n):
                for c in range(k, n):
                    if M[r][c] != 0:
                        return False
            return True
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            for r in range(n):
                M[r][k], M[r][piv] = M[r][piv], M[r][k]
        p = M[k][k]
        for r in range(k + 1, n):
            fac = M[r][k] / p
            if fac != 0:
                for c in range(k + 1, n):
                    M[r][c] -= fac * M[k][c]
            M[r][k] = F(0)
            M[k][r] = F(0)
    return True


def check_lewis_frame(us, ws, d):
    for u in us:
        assert sum(x * x for x in u) == 1, "Generator not unit length"
    for a in ws:
        assert a > 0, "Weight not positive"
    S = mat_sum((mat_scale(a, mat_outer(u)) for u, a in zip(us, ws)), d)
    assert S == mat_eye(d), "Frame does not satisfy sum a_i u_i u_i^T = I"
    assert sum(ws) == d


def verify_2d_exact():
    d = 2
    us = ((F(1), F(0)), (F(0), F(1)), (F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))
    ws = (F(1, 2),) * 4
    check_lewis_frame(us, ws, d)
    I2 = mat_eye(2)

    # 1. Tanh map: 625 rational cases
    vals = (F(-4, 5), F(-1, 2), F(0), F(1, 2), F(4, 5))
    for ts in product(vals, repeat=4):
        H = [mat_scale(a, mat_outer(u)) for u, a in zip(us, ws)]
        J = mat_sum((mat_scale(1 - t * t, B) for t, B in zip(ts, H)), d)
        Ds = [mat_sum((mat_scale(-2 * t * (1 - t * t) * u[k], B) for t, u, B in zip(ts, us, H)), d) for k in range(d)]
        assert is_psd_exact(J) and is_psd_exact(mat_sub(I2, J))
        M = mat_inv(J)
        assert is_psd_exact(mat_sub(mat_scale(F(4), I2), mat_sum((mat_mul(D, D) for D in Ds), d)))
        M2 = mat_mul(M, M)
        M4 = mat_mul(M2, M2)
        assert mat_tr(M4) <= sum(a / (1 - t * t) ** 4 for a, t in zip(ws, ts))
        assert sum(mat_frob_sq(mat_mul(mat_mul(M, D), M)) for D in Ds) <= 4 * mat_tr(M4)

    # Negative control: breaking coisometry breaks sum D_k^2 <= 4 I
    H_bad = [mat_scale(F(20), mat_outer(u)) for u in us]
    Ds_bad = [mat_sum((mat_scale(-2 * F(1, 2) * F(3, 4) * u[k], B) for u, B in zip(us, H_bad)), d) for k in range(d)]
    assert not is_psd_exact(mat_sub(mat_scale(F(4), I2), mat_sum((mat_mul(D, D) for D in Ds_bad), d)))

    # Positive & negative geometric covering controls for [-1, 1]^2
    for den, expected in ((1, True), (3, False)):
        covered = all(any(abs(F(a, 2) - den * k) <= 1 for k in range(-1, 2)) for a in range(2 * den))
        assert covered == expected

    # 2. Sharper map (beta^2 = 1/2): 81 rational cases
    for ts in product((F(-2, 3), F(0), F(2, 3)), repeat=4):
        H = [mat_scale(a * (1 - t * t), mat_outer(u)) for u, a, t in zip(us, ws, ts)]
        J = mat_sum(H, d)
        M = mat_inv(J)
        Ds = [mat_sum((mat_scale(t * u[k], B) for t, u, B in zip(ts, us, H)), d) for k in range(d)]
        left = mat_sum((mat_mul(mat_mul(D, M), D) for D in Ds), d)
        assert is_psd_exact(mat_sub(mat_scale(F(1, 2), J), left))
        M3 = mat_mul(mat_mul(M, M), M)
        frob_sum = sum(mat_frob_sq(mat_mul(mat_mul(M, D), M)) for D in Ds)
        tr_mid = mat_tr(mat_mul(M3, left))
        tr_rhs = mat_tr(mat_mul(M, M)) / 2
        assert frob_sum <= tr_mid <= tr_rhs
        assert mat_tr(mat_mul(M, M)) <= sum(a / (1 - t * t) ** 2 for a, t in zip(ws, ts))

    print("[PASS] 2D exact checks: 625 tanh + 81 sharper + positive/negative controls")


def verify_higher_dim_exact():
    """Exact rational checks in d=3 (unequal weights, 6 vectors) and d=4 (unequal weights, 8 vectors)."""
    # d=3: 2 orthonormal bases with unequal weights 1/3 and 2/3
    # Basis 1: standard e1, e2, e3 (weight 1/3 each)
    # Basis 2: rational orthogonal matrix (1/3)*[[2, -2, 1], [1, 2, 2], [2, 1, -2]] (weight 2/3 each)
    us3 = (
        (F(1), F(0), F(0)),
        (F(0), F(1), F(0)),
        (F(0), F(0), F(1)),
        (F(2, 3), F(-2, 3), F(1, 3)),
        (F(1, 3), F(2, 3), F(2, 3)),
        (F(2, 3), F(1, 3), F(-2, 3)),
    )
    ws3 = (F(1, 3), F(1, 3), F(1, 3), F(2, 3), F(2, 3), F(2, 3))
    check_lewis_frame(us3, ws3, 3)

    # Parameterize sech(beta s_i) = (1 - t_i^2)/(1 + t_i^2), tanh(beta s_i) = 2 t_i / (1 + t_i^2)
    # so phi'_i proportional to s_i_val > 0 and (phi''_i / phi'_i)^2 = beta^2 * tanh^2 <= beta^2 = 1/2.
    # For exact rational checks, take rho_i = phi'_i in (0, 1] and tau_i = phi''_i / phi'_i with tau_i^2 <= 1/2.
    # With beta^2 = 1/2, we can set tau_i = r_i where r_i in {-7/10, 0, 7/10} (49/100 <= 1/2)
    # and arbitrary positive rational rho_i in {1/10, 1/2, 9/10} (representing severe anisotropy).
    cases3 = [
        ((F(1, 10), F(9, 10), F(1, 2), F(1, 5), F(4, 5), F(1, 10)),
         (F(7, 10), F(-7, 10), F(1, 2), F(-3, 5), F(7, 10), F(-7, 10))),
        ((F(1, 25), F(1, 25), F(1), F(1, 2), F(1, 25), F(9, 10)),
         (F(-7, 10), F(7, 10), F(0), F(7, 10), F(-1, 2), F(7, 10))),
        ((F(1, 5), F(2, 5), F(3, 5), F(4, 5), F(1), F(1, 10)),
         (F(7, 10), F(7, 10), F(-7, 10), F(-7, 10), F(1, 5), F(-3, 5))),
    ]
    for rhos, taus in cases3:
        H = [mat_scale(a * rho, mat_outer(u)) for u, a, rho in zip(us3, ws3, rhos)]
        J = mat_sum(H, 3)
        M = mat_inv(J)
        Ds = [mat_sum((mat_scale(tau * u[k], B) for tau, u, B in zip(taus, us3, H)), 3) for k in range(3)]
        left = mat_sum((mat_mul(mat_mul(D, M), D) for D in Ds), 3)
        assert is_psd_exact(mat_sub(mat_scale(F(1, 2), J), left))
        M2 = mat_mul(M, M)
        M3 = mat_mul(M2, M)
        frob_sum = sum(mat_frob_sq(mat_mul(mat_mul(M, D), M)) for D in Ds)
        tr_mid = mat_tr(mat_mul(M3, left))
        tr_rhs = mat_tr(M2) / 2
        assert frob_sum <= tr_mid <= tr_rhs
        assert mat_tr(M2) <= sum(a / (rho * rho) for a, rho in zip(ws3, rhos))

    # d=4: standard basis (weight 1/4) + Hadamard-4 orthogonal basis (weight 3/4)
    us4 = (
        (F(1), F(0), F(0), F(0)),
        (F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(1), F(0)),
        (F(0), F(0), F(0), F(1)),
        (F(1, 2), F(1, 2), F(1, 2), F(1, 2)),
        (F(1, 2), F(-1, 2), F(1, 2), F(-1, 2)),
        (F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)),
        (F(1, 2), F(-1, 2), F(-1, 2), F(1, 2)),
    )
    ws4 = (F(1, 4),) * 4 + (F(3, 4),) * 4
    check_lewis_frame(us4, ws4, 4)

    rhos4 = (F(1, 20), F(1, 2), F(9, 10), F(1, 10), F(4, 5), F(1, 5), F(1, 20), F(3, 5))
    taus4 = (F(7, 10), F(-7, 10), F(3, 5), F(-7, 10), F(1, 2), F(-3, 5), F(7, 10), F(-1, 2))
    H4 = [mat_scale(a * rho, mat_outer(u)) for u, a, rho in zip(us4, ws4, rhos4)]
    J4 = mat_sum(H4, 4)
    M4 = mat_inv(J4)
    Ds4 = [mat_sum((mat_scale(tau * u[k], B) for tau, u, B in zip(taus4, us4, H4)), 4) for k in range(4)]
    left4 = mat_sum((mat_mul(mat_mul(D, M4), D) for D in Ds4), 4)
    assert is_psd_exact(mat_sub(mat_scale(F(1, 2), J4), left4))
    M4_sq = mat_mul(M4, M4)
    M4_cb = mat_mul(M4_sq, M4)
    frob4 = sum(mat_frob_sq(mat_mul(mat_mul(M4, D), M4)) for D in Ds4)
    assert frob4 <= mat_tr(mat_mul(M4_cb, left4)) <= mat_tr(M4_sq) / 2
    assert mat_tr(M4_sq) <= sum(a / (rho * rho) for a, rho in zip(ws4, rhos4))

    print("[PASS] 3D and 4D exact asymmetric/anisotropic Lewis-frame checks passed")


def verify_constants_and_lower_bound():
    # Exact upper enclosure for e: sum_{k=0}^9 1/k! + 11/(10 * 10!) > e
    e_hi = sum(F(1, factorial(k)) for k in range(10)) + F(11, 10 * factorial(10))
    assert F(3, 4) * (1 + e_hi) < F(1671, 1000) ** 2

    # Exact lower-bound inequalities (Theorem 2 / Beck-Everett Corollary 8 repair)
    assert 10 * (220 ** 5) < 351 ** 5
    assert (F(11, 9) ** 5) * 10 < F(39, 20) ** 5
    assert F(1, 8) + F(1, 48) < F(1, 6)
    assert F(39, 20) < 2

    print("[PASS] Exact constant enclosure sqrt(3(1+e)/4) < 1.671 and Theorem 2 inequalities verified")


def main():
    verify_2d_exact()
    verify_higher_dim_exact()
    verify_constants_and_lower_bound()
    print("ALL ZONOTOPE FLATNESS EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
