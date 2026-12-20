"""Scalar and finite-dimensional checks for Unfrozen-Measure.tex.

The measure, limiting, Sobolev and probability arguments are not simulated.
"""
from fractions import Fraction as F
from itertools import product

from flint import arb as R, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("run with assertions enabled")
ctx.prec = 224


def formulas():
    r, h, s, t, u, v = S.symbols("r h s t u v", positive=True)
    kernel = S.exp(-r**2/(4*h))/(4*S.pi*h)**2
    newton = S.exp(-r**2/(4*h))/(4*S.pi**2*r**2)
    assert S.simplify(S.diff(newton, h)-kernel) == 0
    primitive = -S.log(u+v)
    assert S.simplify(S.diff(primitive, u, v)-(u+v)**(-2)) == 0

    def rectangle(a, b, c, d):
        return S.factor((a+d)*(b+c)/((a+c)*(b+d)))

    assert S.cancel(rectangle(s, t, s, t)-(s+t)**2/(4*s*t)) == 0
    assert S.cancel((s/t)*rectangle(s, t, s, t)-((1+s/t)/2)**2) == 0
    assert S.cancel(rectangle(s, t, t, v)-1 -
                    (t-s)*(v-t)/((s+t)*(t+v))) == 0
    assert S.cancel(rectangle(s, t, t, v)-2 +
                    2*(s*v+t**2)/((s+t)*(t+v))) == 0
    k, a, b, x, y, w, lag = S.symbols("k a b x y w lag")
    m = 1+k/2
    # Log of ratio of transformed measures with x the integrated fast loss,
    # y the actual slow log loss and w the incoming heat noise.
    assert S.expand(lag+(x-m*lag-w)-y-(-k*lag/2-w)-(x-y)) == 0
    # (12) after applying the external heat multiplier h.
    q = a-b
    assert S.expand(h*(q-w)-(h-1)*q - (q-h*w)) == 0
    assert S.expand(h*(a-u)-q-(h-1)*a-(b-h*u)) == 0
    print("PASS Newton kernel, covariance rectangles, normalization and potential")


def covariance():
    count = 0
    for i, j, m in product(range(1, 33), range(1, 33), range(-4, 5)):
        t = R(2)**m
        s = t/R(2)**i
        v = t*R(2)**j
        cross = (2*t*(s+v)/((s+t)*(t+v))).log()
        assert 0 < cross < R(2).log()
        fine = ((s+t)**2/(4*s*t)).log()
        coarse = ((t+v)**2/(4*t*v)).log()
        whole = ((s+v)**2/(4*s*v)).log()
        assert (fine+coarse+2*cross-whole).contains(0)
        assert fine > 0 and coarse > 0
        count += 1
    print("PASS", count, "interval enclosures for adjacent heat covariances")


def exponents():
    count = 0
    for n in range(1, 13):
        for j in range(1, 2**n):
            k = F(2*j, 2**n)
            q = 4/(2-k)
            P = q*q
            p = q/(q-1)
            assert 1 < p < 2 < q < P
            gamma = (1/q-1/P)/(1-1/P)
            gap = gamma-k*(p-1)/2
            assert gamma == 1/(q+1)
            assert gap == (2-k)/(2*(q*q-1)) > 0
            count += 1
    print("PASS", count, "strict gaps in the heat integral, kappa below two")


def cells():
    # One atom with initial transformed mass S, reference M, residual cutoff
    # f, tilt R and nonnegative slack d. All inequalities are pointwise.
    count = 0
    for S0, M, c, w, z, f in product(range(7), range(5), range(5),
                                     range(1, 6), range(4), range(6)):
        if c*M > S0:
            continue
        R0 = F(w, 3)
        M1 = R0*M
        S1 = R0*S0+z
        H = max(0, F(f, 5)*S0-c*M)
        assert 0 <= R0*H <= S1-c*M1
        count += 1
    print("PASS", count, "finite positive-part and comparison configurations")


def energy():
    def step(v):
        return [(v[k-1]+2*x+v[(k+1) % len(v)])/4
                for k, x in enumerate(v)]

    def plus(v, w):
        return [x+y for x, y in zip(v, w)]

    def minus(v, w):
        return [x-y for x, y in zip(v, w)]

    def heat(v, n):
        total = [F(0)]*len(v)
        for _ in range(n):
            total = plus(total, v)
            v = step(v)
        return total, v

    # T=I+discrete Laplacian, N_h=I+...+T^(h-1).
    count = 0
    for n, j in product(range(3, 10), range(6)):
        A = A0 = [F(1+(k*k+j) % 9) for k in range(n)]
        B = B0 = [F(1+(k+j*j) % 7) for k in range(n)]
        total = [F(0)]*n
        for u in range(5):
            total = plus(total, A)
            A = step(A)
            loss = [min(a, b)*F((k+u+j) % 5, 6)
                    for k, (a, b) in enumerate(zip(A, B))]
            A, B = minus(A, loss), minus(B, loss)
            for h in range(1, 6):
                V, _ = heat(minus(B0, B), h)
                _, smooth = heat(total, h)
                N, _ = heat(minus(A0, A), h)
                first, _ = heat(A0, h)
                assert V == plus(minus(smooth, total), N)
                assert all(0 <= x <= b for x, b in zip(V, plus(smooth, first)))
                count += 1
    print("PASS", count, "exact discrete heat and future-loss identities")


if __name__ == "__main__":
    formulas()
    covariance()
    exponents()
    cells()
    energy()
