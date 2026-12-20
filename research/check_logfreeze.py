"""Checks for Logarithmic-Freezing.tex, 20 December 2026.

The radial tests use exact rational coefficients. No Brownian simulation
or particle extrapolation is used. They test the potential identity and
the sign of the reverse generator, not the probabilistic estimates.
"""

from fractions import Fraction as Q
from math import factorial
import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def times(c, x):
    return tuple(c*a for a in x)


def lap(x):
    # In R^4, Delta |x|^(2k) = 4k(k+1)|x|^(2k-2).
    return tuple(4*k*(k+1)*x[k] for k in range(1, len(x)))+(Q(0),)


def heat_and_integral(x, r):
    f = x
    total = times(0, x)
    integral = total
    for h in range(len(x)):
        total = plus(total, times(r**h/factorial(h), f))
        integral = plus(integral, times(r**(h+1)/factorial(h+1), f))
        f = lap(f)
    assert f == times(0, x)
    assert lap(integral) == plus(total, times(-1, x))
    return total, integral


def potential():
    # A(v) is a radial polynomial with time-polynomial coefficients.
    # Choose B=beta A + C so that C_v=Delta((beta-1)A+C).
    tests = coeffs = 0
    for degree in (1, 2, 3, 4, 5):
        p = degree+1
        zero = (Q(0),)*p
        for beta in (Q(1), Q(1, 2), Q(3, 7), Q(1, 1024)):
            A = [tuple(Q((-1)**(i+k)*(1+i*k+p), k+1) for k in range(p))
                 for i in range(4)] + [zero]*(p+1)
            C = [tuple(Q(k+1, k+2) for k in range(p))]
            for n, a in enumerate(A):
                C.append(times(Q(1, n+1), lap(plus(times(beta-1, a), C[-1]))))
            assert C[-1] == zero
            B = [plus(times(beta, a), c) for a, c in zip(A, C[:-1], strict=True)]
            for r in (Q(1, 8), Q(1), Q(7, 3), Q(65536)):
                P = [heat_and_integral(times(-1, c), r)[1] for c in C]
                for n, (a, b) in enumerate(zip(A, B, strict=True)):
                    ta = heat_and_integral(a, r)[0]
                    tb = heat_and_integral(b, r)[0]
                    dv = times(n+1, P[n+1])
                    diff = plus(ta, times(-1, a))
                    bdiff = plus(tb, times(-1, b))
                    assert diff == plus(dv, bdiff)
                    assert lap(P[n]) == plus(times(beta, diff), times(-1, bdiff))
                    assert plus(lap(P[n]), times(-1, dv)) == times(beta-1, diff)
                    coeffs += 3*p
                tests += 1
    print(f"PASS {tests} radial block tests and {coeffs} coefficient identities")


def powers():
    l = Q(2, 3)
    bound = Q(3, 4)
    potential = Q(4, 5)
    threshold = Q(9, 10)
    lag = Q(3, 2)
    output = Q(11, 12)
    assert l < bound < potential < threshold < output < 1
    assert 2*(threshold-potential) == Q(1, 5)
    assert 2-lag == Q(1, 2)
    assert 1+l-lag/2 == output
    assert 2*l-1 == Q(1, 3)
    assert 1-output == Q(1, 12)
    count = 0
    for j in range(1, 19):
        m = 2**(3*j)
        for r in range(4*(3*j)+6):
            earlier = m*m*2**r
            assert earlier <= 32*m**6
            assert earlier.bit_length()-1 <= 6*(3*j)+5
            for v in (Q(1), Q(11, 8), Q(2)):
                for h in (Q(0), Q(1, 8), Q(1, 4)):
                    # v-h is the time added by the slow heat equation.
                    for q in (Q(2**r-1), max(0, Q(2**r, 2)-1)):
                        assert Q(2**r, 4) <= q+v-h <= 2*2**r
                        count += 1
        for k in range(32):
            E = Q(2**(2*j))*(1+Q(k, 4))
            assert m+E <= 2*E*E/2**j
    print(f"PASS {count} rational lag comparisons and all block exponents")


def endpoints():
    for d in range(1, 1025):
        q = 4*d
        k = 2-Q(1, d)
        P = 2*q*q
        gamma = Q(P-q, q*(P-1))
        assert gamma > k/(2*(q-1))
        assert gamma+(1-gamma)/P == Q(1, q)
    print("PASS 1024 fractional interpolation margins approaching the threshold")


def reaction():
    # Moving mean equation and cancellation of the endpoint derivative.
    q, df, lam, g, v, k = S.symbols("q d lambda G v k", positive=True)
    m = S.Function('m')(q)
    mu = q*m
    nu = -q*q*S.diff(m, q)
    assert S.simplify(q*S.diff(mu, q)-mu+nu) == 0
    # k = d_f / (d_f/lambda + G_4) for fixed parameters in the limit.
    c = df/lam+g
    k0 = df/c
    vc = 32*S.pi**2*c**2
    assert S.simplify(1/k0-1/lam-g/df) == 0
    tau = k*S.sqrt(v)/df
    low = 1/k+k*v/(32*S.pi**2*df**2)
    high = S.sqrt(v)/(2*S.sqrt(2)*S.pi*df)
    assert S.simplify((1+tau**2/(32*S.pi**2))/k-low) == 0
    assert S.simplify(tau/(2*S.sqrt(2)*S.pi*k)-high) == 0
    assert S.simplify((low-high).subs({k: k0, v: vc})) == 0
    assert S.simplify(S.diff(low-high, v).subs({k: k0, v: vc})) == 0
    print("PASS density-to-reaction transfer and both physical branches in (39)")



def proportional_windows():
    # Use x=tau/(4*sqrt(2)*pi), a=alpha_*/(4*sqrt(2)*pi) and c=c_*.
    # The full and restricted entropy estimates then have no π factors.
    count = 0
    for i in range(1, 129):
        x = Q(i, 32)
        a, c = min(x, 1), max(x, 1)
        F = 1+x*x if x <= 1 else 2*x
        assert c*a == x
        assert c+x*a == F
        for j in range(65):
            h = Q(j, 64)
            z = 1-h
            assert c*h+z+x*a <= F
            assert c*(h+z) >= c*h+z
            count += 1
    # Negative-log coordinates in units of L. A choice anywhere in
    # each allowed band is safe even when both candidate endpoints vary.
    schedules = 0
    for J in range(2, 33):
        for d in (Q(1), Q(5, 4), Q(3, 2), Q(2)):
            for width in (Q(0), Q(1, 3), Q(1)):
                for k in range(17):
                    x = d+width
                    previous = Q(0)
                    for j in range(1, J+1):
                        r = x+2*j-1+Q((j*k) % 17, 16)
                        assert previous <= r
                        assert r+1 <= 2*J+4
                        assert r-x >= 1
                        previous = r+1
                    schedules += 1
    # The exponent choices in Sections 10.4, 10.5 and 10.7.
    p, J = S.symbols("p J", positive=True)
    q = p/(p-2)
    assert S.cancel(2/p+1/q-1) == 0
    assert S.cancel(q-1-2/(p-2)) == 0
    assert S.simplify(S.sqrt(1/S.sqrt(J))-J**(-S.Rational(1, 4))) == 0
    # Heat potential gradient norm on the exterior between 1 and sqrt(L).
    r, L = S.symbols("r L", positive=True)
    assert S.simplify(S.integrate(r**3*(r**-2)**2, (r, 1, S.sqrt(L)))
                      - S.log(L)/2) == 0
    print(f"PASS {count} entropy splits and {schedules} annular schedules")
    print("PASS exterior logarithm, entropy gain and weighted heat exponents")


if __name__ == "__main__":
    potential()
    powers()
    endpoints()
    reaction()
    proportional_windows()
