"""Exact finite certificates for the two-index nodal-volume comparison."""
from fractions import Fraction as Q


def require(ok, label):
    if not ok:
        raise ValueError(label)


def certify(d=10**40, jlo=Q(141, 100), rho=Q(4, 5)):
    a, b = Q(1, 10**120), Q(1, 2)
    eta, eps, tol = Q(1, 10**18), Q(1, 10**6), Q(1, 10**7)
    require(0 < a < b < 1 and eta <= Q(1, 2), "indices")
    small = Q(2, d) + 8 * eta**2 + 4*d*a/eta
    precise = Q(8, 15*d) + 8*eta**2 + 2*d*a/((1-a)*eta)
    require(precise < small < Q(1, 10**34), "small-index cap")

    v, width = Q(1, 10**4), Q(1, 10**7)
    i0, i1, j0, j1 = v, v+width, v*jlo, v*jlo+width
    require(0 < i0 < i1 < j0 < j1 < 1, "Poisson windows")
    lo, hi = Q(49, 100), Q(51, 100)
    require(lo < (i0/j1)**2 <= (i1/j0)**2 < hi, "second weight")
    require(25*i1**2 < eps, "exterior tail")

    require(Q(3, 4*d*tol**2) < Q(1, 2), "frequency probability")
    require(Q(1, 3)-tol > Q(1, 4) and 3*tol**2 < eps**2, "lengths")
    require((Q(1, 4)+tol)/(Q(1, 3)-tol) < rho < 1, "transverse margin")
    # exp(-1)>1/3 by the factorial/geometric argument in the text.
    p1, p2 = (Q(1, 3)*Q(24, 25)*Q(1, 2)*width**j for j in (1, 2))
    require(p1 > Q(1, 10**8) and p2 > Q(1, 10**15), "event probabilities")
    h, k = Q(3, 5), Q(5, 4)
    require(hi+eps < h and k*k*(1-h*h) == 1 and h*k**3 < 2, "denominator")
    require(k+2*hi < 3, "deletion")
    curvature = Q(1, 2)**4*(1-rho*rho)/2**3
    gain = curvature*lo**2/4
    require(gain > Q(16, 10**5), "phase gain")
    sep = Q(1, 10**4)
    require(gain-7*eps > sep and Q(16, 10**5)-7*eps > sep, "separated ranges")
    large = p1*p2*sep**2
    require(large > Q(1, 10**31) > small, "strict variance reversal")
    return small, large


def must_reject(label, **variant):
    try:
        certify(**variant)
    except ValueError as exc:
        require(str(exc) == label, "unexpected failure: " + str(exc))
    else:
        raise ValueError("invalid control accepted: " + label)


if __name__ == "__main__":
    upper, lower = certify()
    must_reject("small-index cap", d=1)
    must_reject("second weight", jlo=Q(2))
    must_reject("transverse margin", rho=Q(1))
    print("PASS: exact normalized small-index upper bound", upper)
    print("PASS: exact normalized half-index lower bound", lower)
    print("PASS: dimension, amplitude and transversality negative controls")
