"""Independent finite algebra checks for Local-Curvature.tex.

Uses only the standard library. Rebuilds Cartesian polynomial coefficients
without a radial decomposition or inclusion-exclusion, then compares their
products to the two radial formulas at rational parameters. Other tests
cover the scalar sign, both integral corrections, the one-step benchmark
and the two moving crossing denominators. This program checks identities
on examples. It does not certify the PDE argument or replace Arb bounds.

Jiangjie Qiu, 28 December 2026, CC BY 4.0. Codex assisted with this code.
"""
from fractions import Fraction as F
from math import factorial, comb, prod
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Do not disable assertions.")


def check_crossing():
    # Piecewise affine numerator in the tangent flux coordinate y.
    # Midpoints exactly integrate the pieces where each sign is constant.
    count = 0
    for r in map(F, ("-7/8", "-2/5", "0", "3/7", "9/10")):
        for h in map(F, ("0", "1/37", "1/1019")):
            for v in map(F, ("-7/6", "-1/4", "2/5", "3")):
                val = F(0)
                for start, end in ((-abs(v), F(0)), (F(0), abs(v))):
                    y = (start + end) / 2
                    for sign in (1, -1):
                        x = y + sign*v
                        base = 1 if y > 0 else -1
                        now = 1 if x > 0 else -1
                        den = (1 + r*base)*(1 + (r + sign*h)*now)
                        val += (end-start)*(abs(x) - base*x) / (2*den)
                direction = 1 if v > 0 else -1
                expected = v*v/2 * sum(
                    1 / ((1-sign*r*direction)*(1+sign*(r+sign*h)*direction))
                    for sign in (1, -1))
                assert val == expected
                if not h:
                    assert val == v*v/(1-r*r)
                count += 1
    print("PASS: two crossing denominators in", count, "rational cases")


def check_integrals():
    # The adjoint integral after z=a+(1-a)x^2 is polynomial.
    # In the forward integral use x=sqrt(a+(1-a)z).
    count = 0
    for d in (1, 2, 3):
        p = F(d, 2)
        for m in range(1, 14):
            u = F(m, 14)
            a = u*u
            adjoint = 2*(p+1)*(1-a)*sum(
                comb(d-1, j)*a**(d-1-j)*(1-a)**j / (4-d+2*j)
                for j in range(d))
            forward = 2*(p+1)/(1-a)**2 * (
                (1-u**(d+2))/(d+2) - a*(1-u**d)/d)
            tab_a = [1-a, 1-a*a, 1+(a+4*a*a-8*a**3)/3][d-1]
            tab_f = [1-a/(1+u)**2, F(1), 1+a*(1+2*u)/(3*(1+u)**2)][d-1]
            assert adjoint == tab_a and forward == tab_f
            count += 2
    print("PASS: transformed scalar second moments in", count, "rational cases")


@lru_cache(None)
def hermite(n):
    # Unnormalized probabilists' Hermite polynomial, ascending powers.
    if n < 2:
        return (1,) if n == 0 else (0, 1)
    a = (0,) + hermite(n-1)
    b = hermite(n-2) + (0, 0)
    return tuple(x-(n-1)*y for x, y in zip(a, b))


def check_sign_matrix():
    # E[He_o(X) sign(X) He_e(X)] / mu. Odd absolute powers have
    # moments mu * 2^j j!. This code does not integrate by parts.
    count = 0
    for o in range(1, 32, 2):
        for e in range(0, 32, 2):
            raw = [0] * (o+e+1)
            for i, x in enumerate(hermite(o)):
                for j, y in enumerate(hermite(e)):
                    raw[i+j] += x*y
            val = sum(raw[2*i+1]*2**i*factorial(i) for i in range((o+e+1)//2))
            assert val*(o-e) == o*hermite(o-1)[0]*hermite(e)[0]
            if o > e > 0:
                assert val*hermite(o-1)[0]*hermite(e)[0] > 0
            count += 1
    print("PASS: direct Gaussian sign products in", count, "cases")


def times(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            k = tuple(u+v for u, v in zip(i, j))
            out[k] = out.get(k, 0) + x*y
    return out


def cartesian(d, k, n, v, degree):
    # Directly in all d*k Cartesian variables, with untouched slot labels.
    # Tilted covariance and squared mean are built as quadratic polynomials.
    s = 1 if n % 2 == 0 else -1
    lam = (1+s*v)/(1+n*v)
    quad = {}
    mean = {}
    for i in range(k):
        for j in range(k):
            for a in range(d):
                exp = [0]*(d*k)
                exp[i*d+a] += 1
                exp[j*d+a] += 1
                exp = tuple(exp)
                quad[exp] = quad.get(exp, 0) + ((s*v if i == j else 0) - v*lam)/2
                mean[exp] = mean.get(exp, 0) + lam/(d*n)
    power = {(0,)*(d*k): F(1)}
    out = {}
    for m in range(1, degree+1):
        extra = times(power, mean)
        power = {key: val/m for key, val in times(power, quad).items()}
        for key in power.keys() | extra.keys():
            # Keep exactly the monomials in which every slot is active.
            if all(any(key[i*d:(i+1)*d]) for i in range(k)):
                out[key] = power.get(key, 0) + extra.get(key, 0)
    return out


def rising(x, j):
    return prod(x+i for i in range(j))


def radial(d, ell, m, j, n, v):
    tau = (-1)**n * v
    lam = (1+tau)/(1+n*v)
    beta = tau-ell*v*lam
    a = beta**j
    if j:
        a += 2*j*ell*lam/(d*n)*beta**(j-1)
    return tau**(m-j)*a


def gram(d, k, n, v, n2, v2, degree):
    total = 0
    for ell in range(1, k+1):
        for m in range(1, degree+1):
            for j in range(m+1):
                norm = (rising(F(d,2), j)*rising(F(d*(ell-1),2), m-j)
                        / (factorial(j)*factorial(m-j)))
                total += ((-1)**(k-ell)*comb(k, ell)*norm
                          * radial(d, ell, m, j, n, v)
                          * radial(d, ell, m, j, n2, v2))
    return total


def check_tensors():
    count = 0
    for d in (1, 2, 3):
        for k in range(1, 5):
            degree = 3 if k <= 2 else 2
            for n, n2 in ((5, 7), (6, 8), (5, 8), (6, 7)):
                v, v2 = F(3, 11), F(5, 12)
                a = cartesian(d, k, n, v, degree)
                b = cartesian(d, k, n2, v2, degree)
                direct = sum(x*b.get(index, 0)*prod(map(factorial, index))
                             for index, x in a.items())
                assert direct == gram(d, k, n, v, n2, v2, degree)
                count += 1
    print("PASS: direct Cartesian tensor products in", count, "cases")


def check_benchmarks():
    for d in (1, 2, 3):
        exponent = F(-d, 2)
        second = (exponent*(exponent-1)/2) * F(2, 3)/4
        assert second/2 == F(d*(d+2), 96)
    print("PASS: all one-step coefficients")


if __name__ == "__main__":
    check_crossing()
    check_integrals()
    check_sign_matrix()
    check_tensors()
    check_benchmarks()
