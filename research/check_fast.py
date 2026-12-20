"""Independent scalar checks for Fast-Regime.tex.

The symbolic identities and real-ball comparisons here concern the exact
linear response, the Gaussian integrals, and the bookkeeping of exponents.
They do not verify a stochastic limit or establish a numerical K threshold.
"""

from fractions import Fraction as Q
from flint import arb as R, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 224


def response():
    t, s, d, w, z = S.symbols("t s d w z", positive=True)
    K = 1+d
    h = t-s
    fast, slow = S.exp(-K*w*h), S.exp(-w*h)
    avg = (slow-fast)/(d*w*t)
    A, B = s/t*(fast-avg), s/t*(slow-avg)
    for rate, value in ((K, A), (1, B)):
        err = S.diff(value, t)+rate*w*value+(A+B)/t
        assert S.simplify(err) == 0
        assert S.simplify(value.subs(t, s)-1) == 0
        assert S.simplify(S.limit(value, w, 0)-s*s/(t*t)) == 0
    charge = t*(A-B)
    e = S.diff(charge, t, 2)+(1+K)*w*S.diff(charge, t)+K*w*w*charge
    assert S.simplify(e) == 0
    gaussian = S.exp(-(1+d*z)*w*t)
    U, V = S.integrate(z*gaussian, (z, 0, 1)), S.integrate((z-1)*gaussian, (z, 0, 1))
    for rate, value in ((K, U), (1, V)):
        err = S.diff(value, t)+rate*w*value+(U+V)/t
        assert S.simplify(err) == 0
    assert S.simplify(S.limit(U-V, t, 0)-1) == 0
    print("PASS both propagators, incoming trace, neutral data and zero frequency")


def exponents():
    # At each rational epsilon compare the exponents of L=log K.
    cases = 0
    for num in range(1, 81):
        for den in (1, 2, 3, 4, 17, 100, 1001):
            e = Q(num, den)
            tau = -5-e
            d = min(Q(1, 3), e/2)
            rho = max((1+tau)/3, Q(3, 2)+tau/2)
            assert 1+rho <= -d
            n = int(3/d)+1
            high = max(-n*d, tau/2+Q(1, 4))
            assert high <= -Q(9, 4) and 1+high <= -Q(5, 4)
            assert 2+high < 0
            assert tau+Q(5, 2) < 0 and tau+2 < 0
            cases += 1
    # In four dimensions Young gain 1/8 for the heat and gradient terms.
    q = Q(8, 7)
    assert Q(3, 4)*q < 1
    assert Q(1, 2)+4*(1/q-1) == 0
    # Dyadic moment partition endpoints after summation by residue classes.
    count = 0
    for p in range(4, 514, 2):
        for n in range(1, p//2+1):
            count += 1
            b2, bp = Q(2*(p*n-p), p-2), Q(p*(p-2*n), p-2)
            assert b2+bp == p and b2 >= 0 and bp >= 0
            assert Q(n, p) == b2/(2*p)+bp/(p*p)
    print("PASS", cases, "power checks, Young gain,", count, "partition counts")


def closed_integrals():
    # delta = 2/(K-1). Integrate first in w on the full square. The
    # logarithmic forms will be compared below to a triangular decomposition.
    z, w, delta = S.symbols("z w delta", positive=True)
    L0, L1, L2 = S.log(delta), S.log(1+delta), S.log(2+delta)
    rhs = [
        2*L1-L0-L2,
        delta*L0-(1+2*delta)*L1+(1+delta)*L2,
        -delta**2*L0/2+(delta**2-1)*L1+(1-delta**2/2)*L2-S.Rational(1, 2),
    ]
    for f, val in zip((S.Integer(1), z, z*w), rhs):
        result = S.integrate(S.integrate(f/(delta+z+w)**2, (w, 0, 1)), (z, 0, 1))
        assert S.simplify(S.expand_log(S.simplify(result), force=True)-val) == 0
    assert S.limit(rhs[1]-rhs[2], delta, 0) == S.Rational(1, 2)
    assert S.limit(rhs[2], delta, 0) == S.log(2)-S.Rational(1, 2)
    assert S.limit((rhs[0]-2*rhs[1]+rhs[2])/(-S.log(delta)), delta, 0) == 1
    assert S.simplify(rhs[1]-rhs[2]+delta*(1+delta/2)*rhs[0]-S.Rational(1, 2)) == 0
    # z below denotes minus log(1-r^2), common to both formulas.
    k = S.symbols("K", positive=True)
    r = (k-1)/(k+1)
    J = (k/(k-1))**2*(S.Rational(1, 2)-2*k*z/(k-1)**2)
    phi = 2*(r*r-(1-r*r)*z)/r**4
    assert S.simplify(J/(16*k**2)-phi*(2/(k+1))**2/256) == 0
    print("PASS three square integrals, limiting coefficients, fixed-contrast normalization")


def closed_values(k):
    d = 2/(k-1)
    u, v, w = d.log(), (1+d).log(), (2+d).log()
    f = (k/(k-1))**2
    return [f*x for x in [
        2*v-u-w,
        d*u-(1+2*d)*v+(1+d)*w,
        -d**2*u/2+(d*d-1)*v+(1-d*d/2)*w-R(1)/2,
    ]]


def triangle_values(k):
    # Integrate polynomials in r=z+w separately over r<=1 and r>=1.
    def primitives(r):
        d = k-1
        x = 2+d*r
        return [
            -1/x/d,
            (x.log()+2/x)/d**2,
            (x-4*x.log()-4/x)/d**3,
            (x*x/2-6*x+12*x.log()+8/x)/d**4,
        ]

    a, b, c = [primitives(R(i)) for i in (0, 1, 2)]
    lo, hi = [y-x for x, y in zip(a, b)], [y-x for x, y in zip(b, c)]
    return [k**2*y for y in [
        lo[1]+2*hi[0]-hi[1],
        lo[2]/2+hi[1]-hi[2]/2,
        lo[3]/6-2*hi[0]/3+hi[1]-hi[3]/6,
    ]]


def numerical():
    ratios = [R(1)+R(1)/2**j for j in range(1, 17)]
    ratios.extend(R(2)**j for j in range(1, 97))
    for k in ratios:
        a, b, c = closed_values(k)
        other = triangle_values(k)
        for x, y in zip((a, b, c), other):
            assert (x-y).contains(0) and x>0 and y>0
            assert (x-y).abs_upper() < R("1e-30")
        fast, slow, excess = c, a-2*b+c, b-c
        assert fast>0 and slow>0 and excess>0
        assert fast*slow > excess*excess
    assert abs(excess-R(1)/2) < R("1e-24")
    assert abs(fast-R(2).log()+R(1)/2) < R("1e-24")
    assert abs(slow/k.log()-1) < R(".04")
    print("PASS",len(ratios),"contrast checks in 224-bit real balls")
    print("PASS excess coefficient at K=2^96",excess/(16*R.pi()**2))


if __name__ == "__main__":
    response()
    exponents()
    closed_integrals()
    numerical()
