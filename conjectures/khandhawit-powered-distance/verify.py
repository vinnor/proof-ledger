"""Exact finite part of the triangular-power lemma. Python 3.12+, stdlib.
Finite controls for the accompanying mathematical proof.
"""
from fractions import Fraction as Q
from math import comb, factorial as fact, lcm

L = 117
ENDPOINTS = Q(2, 3), Q(1)
X = 64


def require(ok):
    if not ok:
        raise AssertionError("certificate failed")


def moment(p, d):
    # Integral_0^1 t^d (1-t^2)^p dt, by a polynomial expansion.
    return sum(Q((-1)**i * comb(p, i), d + 2*i + 1) for i in range(p+1))


def coefficients(p, a, degree=L, x=X):
    even, odd = moment(p, 0), moment(p, 1)
    result = []
    for k in range(degree+1):
        if k in (1, 7, degree):
            require(even == moment(p, 2*k))
            require(odd == moment(p, 2*k+1))
        result.append((even - a*odd) * (-x*x)**k / fact(2*k))
        even *= Q(2*k+1, 2*k+2*p+3)
        odd *= Q(k+1, k+p+2)
    return result


def bernstein(c):
    # t^k = sum_{i>=k} C(i,k)/C(L,k) B_{i,L}(t).
    u = [v / comb(L, k) for k, v in enumerate(c)]
    scale = lcm(*(v.denominator for v in u))
    z = [v.numerator * (scale // v.denominator) for v in u]
    return [sum(comb(i, k)*z[k] for k in range(i+1)) for i in range(L+1)]


def certify(b, depth=0):
    if min(b) > 0:
        return 1
    require(depth < 8)
    # de Casteljau subdivision at 1/2. Each triangle row j omits
    # the 2^-j normalization; rescale both outputs by 2^L.
    left, right = [], []
    for j in range(L+1):
        left.append(b[0] << (L-j))
        right.append(b[-1] << (L-j))
        b = [v+w for v, w in zip(b, b[1:])]
    return certify(left, depth+1) + certify(right[::-1], depth+1)


def tail(p, a):
    # Bound sum of |f^(j)(1)| / 64^(j-1) over j>=2.
    c = [(-1)**(d//2)*comb(p, d//2)*(1 if d%2 == 0 else -a)
         for d in range(2*p+2)]
    def deriv(j):
        return fact(j)*sum(c[d]*comb(d, j) for d in range(j, len(c)))
    require(deriv(0) == deriv(1) == 0)
    return sum(abs(deriv(j))*Q(1, X**(j-1)) for j in range(2, len(c)))


def main():
    require(L % 2 == 1 and moment(8, 0) < Q(1, 3))
    require(201**2 >= fact(8) and 72**2 >= fact(7))
    require(201*16 + 8*72*4 == 5520)
    require(5520 * 16**4 < Q(2, 3)*64**6)
    require(1840 < Q(2, 3)*64**2)
    # Controls: at x=0 the kernel integrates positively; without
    # the triangle the p=2 transform at x=8 is negative (even index
    # gives an upper cosine polynomial).
    require(moment(2, 0)-moment(2, 1) == Q(11, 30))
    require(sum(coefficients(2, Q(0), degree=32, x=8)) < 0)
    for a in ENDPOINTS:
        leaves = [certify(bernstein(coefficients(p, a))) for p in range(2, 64)]
        require(all(tail(p, a) < a for p in range(2, 8)))
        print(f"a={a}: 62 lower polynomials, {sum(leaves)} positive leaves; "
              "6 endpoint bounds passed")
    print("PASS: finite inequalities and controls")


if __name__ == "__main__":
    main()
