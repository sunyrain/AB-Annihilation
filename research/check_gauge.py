"""Finite checks for Contact-Gauge.tex.

Exact integer and rational calculations cover the core combinatorial
bounds and an independent-coordinate test of the resampling argument.
No stochastic PDE, Hausdorff theorem or limit is formalized here.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def factorial_bounds():
    # The multinomial coefficients cancel against lower factorial moments.
    def multinomial_parts(m, p):
        if p == 1:
            yield (m,)
            return
        for i in range(m+1):
            for rest in multinomial_parts(m-i, p-1):
                yield (i, *rest)

    vectors = 0
    for m in range(1, 13):
        for p in range(2, 7):
            count = active = 0
            for powers in multinomial_parts(m, p):
                denominator = prod(factorial(i) for i in powers)
                assert factorial(m) % denominator == 0
                count += 1
                active += powers.count(m) == 1
            assert count == comb(m+p-1, p-1) and active == p
            vectors += count
    print("PASS", vectors, "multinomial vectors and single-variable counts")

    for m in range(1, 251):
        L = 2
        while L**3 < m:
            L += 1
        assert m <= L**3 <= 8*m
        assert comb(m+L**3-1, L**3-1) <= 2**(9*m)
        assert factorial(m) <= m**m
        assert factorial(2*m) <= 4**m*factorial(m)**2
        # Core centers with equal color have distance at least 2/L.
        assert F(32, 16*L) == F(2, L)
    for p in (2, 6, 11, 20):
        # Independent finite examples of closing the recursive moment bound.
        for m in range(8*p, 12*p):
            assert 2*p <= 2**m
            assert 2*comb(m+p-1, p-1) <= 2**m
    print("PASS 250 moment orders, grid geometry and absorption thresholds")


def gaussian_and_packing():
    for n in range(1, 70):
        # Coarse nets give a geometric series with linear weight.
        assert sum(8**k*(1+n-k) for k in range(n+1)) <= 2*8**n
        for k in range(2*n):
            # The fourth power of the test width in standard deviations.
            fourth = F(2)**(2*k-2*n-abs(k-n))
            assert fourth == (F(2)**(-3*(n-k)) if k <= n else 2**(k-n))
    count = 0
    for L in range(2, 42):
        for K in range(31):
            # Work with a deliberately non-square mesh via squared quantities.
            c1, c2 = F(19, 5), F(7, 13)
            x, y = c1**2*K*K, c2**2*L**3
            assert (x+y)**2 >= 4*x*y
            for w in (-K, 0, K):
                assert (w*w-(w-K)**2)/2 == K*w-F(K*K, 2)
            count += 1
    for numerator in range(16, 30):
        alpha = F(numerator, 10)
        d, beta = 3-alpha, alpha/3
        assert 3-d == alpha and 3/alpha == 1/beta
        for m in range(1, 251):
            assert (m+1)*d+alpha-3-m*d == 0
            assert m-m*d/3 == m*beta
    print("PASS 69 net depths,", count, "forcing shifts and 3500 gauge balances")


def resampling():
    # Interior coordinates for one neighboring ball are independent.
    # A low-volume success is decreasing, a boundary failure increasing.
    points = list(product((0, 1), repeat=6))
    p = [F(i+1, i+4) for i in range(6)]
    weights = [prod(w if bit else 1-w for bit, w in zip(row, p))
               for row in points]
    assert sum(weights) == 1
    checks = strict = 0
    for exterior in range(8):
        # Hold the exterior value fixed for every application.
        fail = [sum((i+1)*v for i, v in enumerate(row))+exterior > 17
                for row in points]
        f = sum(w for w, g in zip(weights, fail) if g)
        for cut in range(1, 23):
            success = [sum((7-i)*v for i, v in enumerate(row)) < cut
                       for row in points]
            s = sum(w for w, g in zip(weights, success) if g)
            joint = sum(w for w, a, b in zip(weights, success, fail) if a and b)
            assert joint <= s*f
            strict += joint < s*f
            checks += 1
    assert strict > 0
    print("PASS", checks, "conditional opposite-order tests,", strict, "strict")

    total = 0
    for e in range(3, 22):
        root = F(1, 2**e)
        theta = root**2
        assert theta < F(1, 8)
        assert (1+theta)/2 < 1-theta
        for N in (64, 96, 128, 192, 256, 384):
            ell = F(1, 2**N)
            for n in range((N+3)//4, N//2+1):
                r = F(1, 2**n)
                assert 128*ell/r <= F(1, 16)
                assert r-ell >= r/2
                assert r+theta*r+ell <= 2*r
                assert ell+4*r < 8*r
                # The exterior harmonic barrier pays a factor theta.
                gain = 2*root*2*(theta*r)/(r-ell)
                assert gain <= 8*root*theta
                total += 1
    for m in range(1, 60):
        # For arbitrarily large deterministic tail constants choose theta
        # small *after* fixing them. The two requirements are compatible.
        root = F(1, 128*m*m)
        theta = root**2
        assert 8*m*root*m < F(1, 4)
        assert m*(theta+root**3) < F(1, 4)
    print("PASS", total, "disjoint neighboring balls and resampling bounds")


def failed_tests():
    # Verify the pointwise cost of missed tests before taking expectations.
    total = 0
    for n in range(1, 7):
        lam = F(n, 3)
        for pairs in product(product((0, 1), repeat=2), repeat=n):
            active = sum(i for i, g in pairs)
            blocked = sum(i*(1-g) for i, g in pairs)
            uncovered = not any(i and g for i, g in pairs)
            assert int(uncovered) <= int(active < lam/2)+2*blocked/lam
            total += 1
    print("PASS", total, "outcomes of the boundary-failure counting inequality")


def last_contact():
    count = 0
    # Power normalization on half-open intervals for alpha=2 and 5/2.
    for denom, numerator in ((1, 1), (4, 5)):
        for i in range(1, 10):
            for j in range(i+1, 14):
                for k in range(j+1, 19):
                    p0, p1, p2 = [F(1, x**numerator) for x in (i, j, k)]
                    assert p0-p1+p1-p2 == p0-p2 > 0
                    assert p1/p0 == F(i, j)**numerator
                    # x^denom is physical time in this parametrization.
                    assert (p1/p0)**denom == F(i**denom, j**denom)**numerator
                    count += 1
    for kappa in (1, 2):
        for r in range(2, 51):
            for t in (F(1, 4), F(3, 5), F(2), F(5, 3)):
                pieces = -(-t*r**kappa // 1)
                assert t <= F(pieces, r**kappa) <= t+F(1, r**kappa)
    print("PASS", count, "last-contact interval identities and 392 product covers")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    factorial_bounds()
    gaussian_and_packing()
    resampling()
    failed_tests()
    last_contact()
