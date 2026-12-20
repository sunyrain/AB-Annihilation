"""Exact checks for Palm-Geometry.tex.

These are scalar, kernel and finite counting identities. There is no
simulation or numerical argument for the entropy and particle limits.
"""

from fractions import Fraction as Q
from itertools import product
from flint import arb as R, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 224


def gaussian():
    x, y, z, u, v = S.symbols("x y z u v", real=True)
    # Change of density by two negative shifts and one inverse weight.
    correction = ((x+y-z)**2-x**2-y**2+z**2)/2
    assert S.expand(correction-(x-z)*(y-z)) == 0
    # Shifted heat comparison p_h(x-y) <= (H/h)^2 exp(...) p_H(x).
    h, H = S.symbols("h H", positive=True)
    gap = (x-y)**2/h-x**2/H+y**2/(H-h)
    assert S.cancel(gap - ((H-h)*x-H*y)**2/(H*h*(H-h))) == 0
    # Convolution with Newton potential and accumulated heat.
    r, t = S.symbols("r t", positive=True)
    gaussian = S.exp(-r**2/(4*t))/(4*S.pi*t)**2
    N = 1/(4*S.pi**2*r**2)
    assert S.simplify(S.diff(N*S.exp(-r**2/(4*t)), t)-gaussian) == 0
    # D=4 at k=2 is exactly the logarithmic case in (7).
    a = S.symbols("a", positive=True)
    F = (S.log(a+r**2)+a/(a+r**2))/2
    assert S.cancel(S.diff(F, r)-r**3/(a+r**2)**2) == 0
    assert S.simplify(F.subs(r, 1)-F.subs(r, 0)
                      -(S.log((1+a)/a)-1/(1+a))/2) == 0
    print("PASS two-shift correction, heat comparison, Newton kernel, log cutoff")


def covariance():
    s, b, c, u, w = S.symbols("s b c u w", positive=True)
    primitive = -S.log(w+c*u)/c
    assert S.cancel(S.diff(primitive, u, w)-1/(w+c*u)**2) == 0
    exact = S.log(((s+c)*(1+c*b))/((s+c*b)*(1+c)))/c
    corners = (primitive.subs({u: 1, w: 1})-primitive.subs({u: b, w: 1})
               - primitive.subs({u: 1, w: s})+primitive.subs({u: b, w: s}))
    assert S.simplify(S.expand_log(corners-exact, force=True)) == 0
    count = 0
    for j in range(1, 129):
        b = R(2)**(-j)
        c = 1+b
        for i in range(1, 129):
            s = R(2)**(-i)
            cross = (((s+c)*(1+c*b))/((s+c*b)*(1+c))).log()/c
            common = min(i, j)*R(2).log()
            assert 0 < cross < common
            assert common-cross < 3
            count += 1
    print(f"PASS exact charge covariance and {count} Gaussian enclosures")


def count_palm():
    # A finite periodic lattice. W_i is the count in a ball of radius 1
    # around i, and Z an observable of the counts in the translated system.
    # The Palm formula is tested by summing over all choices of origin.
    count = 0
    for n in range(2, 8):
        for arr in product(range(3), repeat=n):
            if not sum(arr):
                continue
            balls = [sum(arr[j] for j in range(n) if min((i-j) % n, (j-i) % n) <= 1)
                     for i in range(n)]
            # Cells of two sites have diameter 1. The inverse mass test
            # is bounded by the number of cells.
            assert sum(Q(a, w) for a, w in zip(arr, balls, strict=True) if a) <= (n+1)//2
            size_bias = sum(a*(b+1)**2 for a, b in zip(arr, balls, strict=True))
            weights = [j*j+1 for j in range(n)]
            translated = sum(weights[j]*arr[(i+j) % n]*(balls[(i+j) % n]+1)**2
                             for i in range(n) for j in range(n))
            assert translated == sum(weights)*size_bias
            count += 1
    print(f"PASS {count} exact periodic Palm and inverse-mass calculations")


def scales():
    count = 0
    for i in range(49):
        x = Q(i, 24)
        a = min(x, 1)
        h = a*a
        for j in range(81):
            theta = Q(j, 32)
            mass = -2*theta+h*min(theta, 1)
            assert -2*theta <= mass <= -theta
            if theta <= 1:
                assert mass == -(4-2*h)*theta/2
            else:
                assert mass-(-2+h) == -2*(theta-1)
            assert -2*theta-mass == -h*min(theta, 1)
            count += 1
    print(f"PASS {count} rational mass, charge-scale and species-ratio exponents")


if __name__ == "__main__":
    gaussian()
    covariance()
    count_palm()
    scales()
