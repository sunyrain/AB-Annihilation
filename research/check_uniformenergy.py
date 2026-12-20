"""Exact checks for Uniform-Energy.tex.

The finite switching motion checks the signs in the occupation and
response argument. No simulation or discretization enters the proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial

from flint import arb as R, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("run with assertions enabled")
ctx.prec = 224


def kernel():
    x, y, v, h, H = S.symbols("x y v h H", positive=True)
    newton = S.exp(-x**2/(4*h))/(4*S.pi**2*x**2)
    heat = S.exp(-x**2/(4*h))/(4*S.pi*h)**2
    assert S.simplify(S.diff(newton, h)-heat) == 0
    assert S.simplify(S.diff(newton, x, 2)+3*S.diff(newton, x)/x-heat) == 0
    annulus = 2*S.pi**2*x**3/(4*S.pi**2*x**2)**2
    assert S.simplify(annulus-S.diff(S.log(x**2)/(16*S.pi**2), x)) == 0
    gap = (x-y)**2/h-x**2/H+y**2/(H-h)
    assert S.cancel(gap-((H-h)*x-H*y)**2/(H*h*(H-h))) == 0
    assert S.cancel((x-y)*(x-v*y)-x*x-v*y*y+(1+v)*x*y) == 0
    print("PASS heat, Newton, annulus, square comparison and charge product")


def moving_lag():
    # A polynomial in one spatial coordinate also solves the four-dimensional
    # identities when extended constantly in the other coordinates.
    u, x, h, w, T, z, b = S.symbols("u x h w T z b")

    def heat(n, lag):
        if n < 0:
            return S.Integer(0)
        return sum(S.Integer(factorial(n))*lag**k*x**(n-2*k) /
                   (factorial(k)*factorial(n-2*k)) for k in range(n//2+1))

    def primitive(n, lag):
        if n < 0:
            return S.Integer(0)
        return sum(S.Integer(factorial(n))*lag**(k+1)*x**(n-2*k) /
                   (factorial(k+1)*factorial(n-2*k)) for k in range(n//2+1))

    count = 0
    for m, n in product(range(4), range(9)):
        f = u**m*x**n
        g = u**m*heat(n, w)
        r = u**m*n*(n-1)*heat(n-2, w)-S.diff(g, u)
        A = u**m*primitive(n, w)
        J = u**m*n*(n-1)*primitive(n-2, w)-S.diff(A, u)
        d = b*(T-u)
        early = S.diff(g.subs(w, d), u)-(1-b)*S.diff(g.subs(w, d), x, 2)
        assert S.expand(early+r.subs(w, d)) == 0
        L = A.subs(w, h)
        ito = S.diff(L, u)+b*S.diff(L, x, 2)
        assert S.expand(ito-(1+b)*(g.subs(w, h)-f)+J.subs(w, h)) == 0
        q = z*u
        moving = S.diff(L-A.subs(w, q), u)-g.subs(w, h)+(1+z)*g.subs(w, q)
        assert S.expand(moving+J.subs(w, h)-J.subs(w, q)) == 0
        count += 3
    print("PASS", count, "polynomial evolution, Ito and moving-lag identities")


def switching():
    # T has 1/2 holding and 1/4 to each neighbor, killed at the two boundaries.
    # Its full Green operator G=(I-T)^(-1) has an explicit positive kernel.
    def step(v):
        p = [Q(0)]+v+[Q(0)]
        return [(p[i]+2*p[i+1]+p[i+2])/4 for i in range(len(v))]

    def add(v, w):
        return [a+b for a, b in zip(v, w)]

    def sub(v, w):
        return [a-b for a, b in zip(v, w)]

    def green(v):
        n = len(v)
        return [sum(Q(4*(min(i, j)+1)*(n-max(i, j)), n+1)*x
                    for j, x in enumerate(v)) for i in range(n)]

    count = 0
    for n in range(2, 10):
        for y, pattern in product(range(n), range(5)):
            p = [Q(i == y) for i in range(n)]
            high = low = V = green(p)
            assert sub(V, step(V)) == p
            spent = [Q(0)]*n
            for k in range(9):
                # Position and time dependent diffusivity. The flux can also
                # be the sum over two internal states of different speeds.
                flux = [x*Q((i*i+pattern+3*k) % 7, 6)
                        for i, x in enumerate(p)]
                spent = add(spent, flux)
                p = add(p, sub(step(flux), flux))
                assert min(p) >= 0
                V, low = green(p), step(low)
                assert sub(high, V) == spent
                assert all(a <= b <= c for a, b, c in zip(low, V, high))
                # Smoothing by an extra heat step preserves the signed bound.
                assert all(0 <= x <= y0 for x, y0 in zip(
                    step(sub(V, low)), step(sub(high, low))))
                count += 1
    print("PASS", count, "finite positive flux occupations and response signs")


def bridges():
    count = 0
    for i, k, l, j in product(range(1, 17), range(6), range(1, 8), range(17)):
        d = Q(i, 24)+Q(1, 3)
        s = (1-d)*Q(k, 5)
        b = Q(1, 2**l)
        u = d*Q(j, 16)
        v = d-u
        w = u*v/d+b*(s+u)
        a = u+b*s if 2*u <= d else v+b*(s+d)
        assert a/2 <= w <= 2*a
        assert 4*a <= 8
        count += 1
    print("PASS", count, "bridge heat-lag enclosures")


def exponents():
    count = 0
    for j in range(1, 4097):
        k = R(2)*(R(1)-R(1)/(j+1))
        m = 1+k/2
        margin = m-(2*k).sqrt()
        assert margin > 0
        assert (margin-(1-(k/2).sqrt())**2).contains(0)
        c = margin/32
        delta = margin/32
        assert (1-2*c)**2*m**2 > 2*k*(1+4*delta)
        count += 1
    print("PASS", count, "strict Gaussian margins below the threshold")


if __name__ == "__main__":
    kernel()
    moving_lag()
    switching()
    bridges()
    exponents()
