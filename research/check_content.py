"""Independent checks for Contact-Content.tex.

Uses exact rational arithmetic for power counting, comparison and insertion.
High precision transform tests are regression checks only. No random-field
law, Hausdorff estimate or limiting operation is verified here.
"""
from fractions import Fraction as Q
from itertools import product

import mpmath as mp

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 60
tol = mp.mpf("1e-46")


def transitions():
    n = 0
    for g, h, z in product(range(1, 13), range(1, 13), range(1, 11)):
        g, h, z = Q(g, 9), Q(h, 11), Q(z, 10)
        # Integrate the second endpoint using (5), then the first.
        d = 1+(1-z)/h
        assert g*h*d*(1+1/g+z/(h*d)) == (1+g)*(1+h)-z
        n += 1
    print("PASS", n, "exact two-point transform denominators")

    n = 0
    for alpha, i, j, ep in product(("1.51", "2", "2.5", "2.99"), range(1, 11),
                                   range(1, 11), ("0.002", "0.1", "1")):
        a, ep = mp.mpf(alpha), mp.mpf(ep)
        t, u = sorted((mp.mpf(2)**-i, mp.mpf(2)**-j))
        v, w = 1/(t*ep), 1/(u*ep)
        b, c, z = -mp.expm1(-2*t), -mp.expm1(-2*u), mp.exp(-2*(u-t))
        d = 1+w*(1-z)
        joint = d**(-a)*(1+b*(v+w*z/d))**(-a)
        direct = ((1+b*v)*(1+c*w)-b*b*v*w*z)**(-a)
        assert abs(joint-direct) < tol
        cov = joint-((1+b*v)*(1+c*w))**(-a)
        assert -tol < cov < 4*a*v*w*t*t+tol
        n += 1
    print("PASS", n, "entrance covariances on dyadic rays (60 digits)")


def limits():
    n = 0
    for alpha in ("1.6", "2", "2.125", "2.81", "2.99"):
        a = mp.mpf(alpha)
        d = 3-a
        c = (4*mp.pi)**a/mp.gamma(1+a)
        # r = exp(-u/d) removes the power singularity at zero.
        integral = mp.quad(lambda u: mp.exp(-u)*(1-mp.exp(-u/d))/d, [0, 1, mp.inf])
        val = 4*mp.pi*c*2**(-a)*integral
        target = 4*mp.pi*c*2**(-a)/(d*(1+d))
        assert abs(val/target-1) < tol
        for k in (2, 4, 8, 16, 32):
            h = mp.mpf(2)**-k
            p = mp.gammainc(a, 0, 4*mp.pi*h*h, regularized=True)
            scaled = p/(c*h**(2*a))
            assert mp.exp(-4*mp.pi*h*h)-tol <= scaled <= 1+tol
            n += 1
    print("PASS 5 radial integrals and", n, "gamma small-height normalizations (60 digits)")


def scaling():
    n = 0
    for i, j in product(range(151, 300), range(1, 10)):
        a = Q(i, 100)
        d = 3-a
        s = min(1, d)*Q(j, 10)
        p = 1/(4*(a+1))
        assert 6-a-2*d == 3-d
        assert (3+d)/2+(3-d)/2 == 3
        assert (a+1)*p-Q(1, 2) == -Q(1, 4)
        assert s/2-3*s/8 == s/8 > 0
        assert a+s < 3
        n += 1
    print("PASS", n, "scale and integrability balances")


def comparison():
    n = 0
    for g, radius, s in product(range(1, 25), range(21), range(21)):
        gamma = Q(g, 13)
        z, t = Q(radius, 20), Q(s-20, 20)
        c = gamma/(7+gamma)
        cap = 1-c*(1-z*z)*(1+t)
        residual = -c*(1-z*z)-6*c*(1+t)+gamma*cap
        assert residual >= 0
        if z <= Q(1, 2) and t >= -Q(1, 4):
            assert 0 < cap <= 1-9*c/16 < 1
        n += 1
    print("PASS", n, "quadratic barriers and interior contractions")

    n = 0
    for k, j, l, w in product(range(1, 20), range(7), range(10), range(6)):
        r, u, m = Q(1, 2**k), Q(j, 3), 2
        psi, cost = Q(l, 4), Q(w, 5)
        # Worst sign for the collar Laplacian. Bound independent of scale.
        assert (r*r-1)*u+r*r*psi-cost >= -(m+1)
        assert (8/r)**3 * r**3 == 512
        assert r**3*(1/r**3) == 1
        n += 1
    print("PASS", n, "rescaled insertion bounds and cube totals")

    n = 0
    for gap, u, v, e in product(range(1, 8), range(8), range(8), range(-7, 8)):
        b, c = Q(-4, 13), Q(-4, 13)+Q(gap, 11)
        eta, mid = (c-b)/8, (b+c)/2
        assert b+eta*u/7 <= mid+eta*e/7
        assert c-eta*v/7+eta*e/7 >= mid
        n += 1
    print("PASS", n, "two shifted slice comparisons")


if __name__ == "__main__":
    transitions()
    limits()
    scaling()
    comparison()
