"""Reproducible checks for Exact-Exponent.tex.

The only interval enclosure is printed explicitly. Symbolic identities
and finite examples are kept apart from high precision regression tests.
No infinite-volume or stochastic limit is certified by this script.
"""
from fractions import Fraction as F

from flint import arb, ctx
import mpmath as mp
import sympy as sy

if not __debug__:
    raise RuntimeError("Run without -O")

mp.mp.dps = 54


def mesh():
    b, a = sy.symbols("b a", positive=True)
    nchecks = 0
    for n in range(3, 14):
        x = sy.symbols(f"x0:{n}", positive=True)
        potential = sum((x[(j+1) % n]-x[j])**2/(2*b**2)
                        + b*a/(2*(x[j]/sy.sqrt(b))**2) for j in range(n))
        for j in range(n):
            force = (2*x[j]-x[j-1]-x[(j+1) % n])/b**2
            force -= sy.sqrt(b)*a/(x[j]/sy.sqrt(b))**3
            assert sy.simplify(sy.diff(potential, x[j])-force) == 0
            nchecks += 1
    print("PASS", nchecks, "rescaled cycle gradients")


def green():
    tests = 0
    worst = mp.mpf(0)
    for period in (2, 3, 9):
        for mass in map(mp.mpf, (".35", "1", "3.125")):
            for n in (3, 8, 17, 42, 99):
                h = mp.mpf(period)/n
                alpha = mp.acosh(1+mass*h*h/2)
                ev = [mass+4*mp.sin(mp.pi*k/n)**2/h**2 for k in range(n)]
                def direct(i):
                    d = i % n
                    q = mp.exp(-alpha)
                    return h*(q**d+q**(n-d))/(8*mp.pi*mp.sinh(alpha)*(1-q**n))
                for i in {0, 1, n//2, n-1}:
                    f = sum(mp.cos(2*mp.pi*k*i/n)/ev[k] for k in range(n))
                    error = abs(f/(4*mp.pi*period)-direct(i))
                    worst = max(error, worst)
                    residual = (mass+2/h**2)*direct(i)-(direct(i-1)+direct(i+1))/h**2
                    assert abs(residual-(i == 0)/(4*mp.pi*h)) < mp.mpf("1e-46")
                    tests += 1
                cont = mp.coth(mp.sqrt(mass)*period/2)/(8*mp.pi*mp.sqrt(mass))
                assert abs(direct(0)-cont) < h*h
    assert worst < mp.mpf("1e-46")
    print("PASS", tests, "periodic Fourier sums and inverse-matrix residuals")


def identities():
    x, r, z, l, w, u, v = sy.symbols("x r z l w u v", positive=True)
    f = x**r*sy.exp(-x*x/2)
    W = (x*x+r*(r-1)/x**2)/2
    q = 2*r+1
    def operator(g):
        return sy.diff(g, x, 2)/2+(q/2-W)*g
    assert sy.simplify(operator(f)) == 0
    for k in range(12):
        g = x**(2*k)
        expected = (k*(2*(k-1)+q)*x**(2*(k-1))-2*k*g)
        assert sy.simplify(operator(f*g)-expected*f) == 0
    def D(a, b):
        return 1+a*(1-b)
    def R(a, b):
        return a*b/D(a, b)
    # u = exp(-2 t). Differentiate the logarithm of the proposed transform.
    L = -q*sy.log(D(l, u))/2-z*R(l, u)
    assert sy.simplify(-2*u*sy.diff(L, u) -
                       (2*z*R(l, u)**2-(q-2*z)*R(l, u))) == 0
    assert sy.simplify(D(l, u)*D(R(l, u), v)-D(l, u*v)) == 0
    assert sy.simplify(R(R(l, u), v)-R(l, u*v)) == 0
    assert sy.simplify(D(l, u)*(1+w+R(l, u))-(1+l)*(1+w)+l*w*u) == 0
    assert sy.simplify((q-1)*(q-3)-4*r*(r-1)) == 0
    print("PASS killed ground function, 12 generator tests and Laplace semigroup")


def independent_transition():
    # For integer q the square is a sum of squares of q displaced normals.
    # Integrate a one-dimensional displaced density directly in this case.
    count = 0
    for q in (4, 5, 6, 11):
        for t, x, l in ((".4", "2", ".01"), (".125", ".07", "1.75"),
                        ("1.5", "10", ".4"), ("4", ".1", "2.7")):
            t, x, l = map(mp.mpf, (t, x, l))
            u = mp.exp(-2*t)
            def one_shift(mean):
                return mp.quad(lambda z: mp.exp(-l*z**2-(z-mean)**2/(1-u)),
                               [-mp.inf, 0, mean+1, mp.inf])/mp.sqrt(mp.pi*(1-u))
            left = one_shift(mp.sqrt(u*x))*one_shift(0)**(q-1)
            D = 1+l*(1-u)
            assert abs(left-D**(-mp.mpf(q)/2)*mp.exp(-l*u*x/D)) < mp.mpf("1e-42")
            count += 1
    print("PASS", count, "direct displaced-normal quadratures")


def moment_tests():
    count = 0
    for q in (F(31, 10), F(7, 2), F(4), F(13, 3), F(6), F(19, 2), F(18)):
        k = mp.mpf(q.numerator)/(2*q.denominator)
        def moment(s):
            return mp.gamma(k+mp.mpf(s)/2)/mp.gamma(k)/(4*mp.pi)**(mp.mpf(s)/2)
        a = (2*k-1)*(2*k-3)/(64*mp.pi**2)
        assert abs(moment(1)/moment(-3)-a) < mp.mpf("1e-45")
        assert (a < 15/(64*mp.pi**2)) == (q < 6)
        h = mp.mpf("1e-8")
        cdf = mp.gammainc(k, 0, 4*mp.pi*h**2, regularized=True)
        term = (4*mp.pi*h**2)**k/mp.gamma(k+1)
        assert 1-4*mp.pi*h**2 <= cdf/term <= 1
        count += 1
    print("PASS", count, "gamma source balances and endpoint laws")


def transfer():
    count = 0
    for q in (F(13, 4), F(4), F(6), F(21, 2), F(50)):
        for p in range(2, 160):
            k = 1-F(1, p)
            eps = F(1, p)
            lo, hi = k*q-eps, (q+eps)/k
            assert lo < q < hi and q-lo == (q+1)/p
            assert hi-q == (q+1)/(p-1)
            # A sufficient small radius for B=10. Here 2*pi/3 < 3.
            eta = F(1, 10*p)
            assert 3*(p-1)*eta**3*100 < eps
            count += 1
    ctx.prec = 224
    ac = 15/(64*arb.pi()**2)
    digits = 23747152416172915182159249189779
    assert digits < 10**33*ac < digits+1
    print("PASS", count, "two-sided exponent transfers")
    print("PASS 224-bit Arb enclosure: 0.023747152416172915182159249189779"
          " < a_c < 0.023747152416172915182159249189780")


if __name__ == "__main__":
    mesh()
    green()
    identities()
    independent_transition()
    moment_tests()
    transfer()
