"""Finite exact checks for Contact-Transition.tex.

The matrix model uses a one-dimensional Dirichlet Laplacian with clamped
interior columns. It tests projection identities, rather than spatial scaling.
The filtration and branching tests use separate rational probability laws.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

from sympy import Matrix, eye, ones, zeros


def projections():
    n = 19
    A = 2*eye(n)
    for i in range(n-1):
        A[i, i+1] = A[i+1, i] = -1
    G = A.inv()

    def project(left, right):
        B = A[:, left+1:right]
        P = B*(B.T*B).inv()*B.T
        assert P == P.T and P*P == P
        assert P*ones(n, 1) == zeros(n, 1)
        assert P*Matrix(range(n)) == zeros(n, 1)
        Y = G*P
        for i in range(n):
            if not left < i < right:
                assert Y[i, :] == zeros(1, n)
        return P

    root = project(0, 18)
    first = project(2, 8)
    second = project(10, 16)
    inner = project(3, 7)
    for P in (first, second, inner):
        assert root*P == P*root == P
    assert first*second == zeros(n)
    assert first*inner == inner
    outside = root-first-second
    assert outside**2 == outside and outside*first == outside*second == zeros(n)
    # The inherited part in the first child is locally harmonic.
    assert (A*(root-first))[3:8, :] == zeros(5, n)
    assert (root-first)*(root-inner) == root-first
    shift = Matrix([-2 if 6 <= i <= 12 else 7 if i in (1, 17) else 0
                    for i in range(n)])
    assert root*shift == shift
    assert project(6, 12)*shift == zeros(n, 1)
    assert (G*shift)[0] == (G*shift)[-1] == 0
    print("PASS exact clamped projections, nested and disjoint blocks and reset")


def conditional_interiors():
    # Parent radius 2, allowed child contribution 1, revealed norm at most 1.
    values = (-2, -1, 0, 1, 2)
    weights = (1, 2, 5, 3, 1)
    weight = dict(zip(values, weights))
    regular = groups = failures = 0
    for exterior in product(values, repeat=3):
        laws = defaultdict(dict)
        for interiors in product(values, repeat=3):
            revealed = tuple(x if abs(x) > 1 else None for x in interiors)
            actual = max(abs(x+y) for x, y in zip(interiors, exterior))
            visible = max(abs((x or 0)+y) for x, y in zip(revealed, exterior))
            if visible <= 1:
                assert actual <= 2
            if actual <= 2:
                hidden = tuple(x for x in interiors if abs(x) <= 1)
                laws[revealed][hidden] = prod(weight[x] for x in interiors)
        for key, row in laws.items():
            m = key.count(None)
            if not m:
                continue
            visible = max(abs((x or 0)+y) for x, y in zip(key, exterior))
            groups += 1
            if visible <= 1:
                regular += 1
                assert len(row) == 3**m
                total = sum(row.values())
                for hidden, mass in row.items():
                    expected = prod(F(weight[x], 10) for x in hidden)
                    assert F(mass, total) == expected
            elif len(row) < 3**m:
                failures += 1
    assert failures > 0
    print("PASS", regular, "independent conditional blocks among", groups,
          "reveals,", failures, "truncations without the parent test")


def branch():
    def convolve(a, b):
        c = [F(0)]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return c

    count = 0
    for law in ((1, 1, 1, 5), (2, 1, 3, 6), (1, 2, 6)):
        probabilities = [F(x, sum(law)) for x in law]
        mean = sum(i*p for i, p in enumerate(probabilities))
        pairs = sum(i*(i-1)*p for i, p in enumerate(probabilities))
        variance = pairs+mean-mean*mean
        assert mean > 1
        row = [F(0), F(1)]
        for k in range(1, 6):
            table = [F(0)]*((len(row)-1)*(len(law)-1)+1)
            power = [F(1)]
            for i, p in enumerate(probabilities):
                if i:
                    power = convolve(power, row)
                for j, x in enumerate(power):
                    table[j] += p*x
            row = table
            assert sum(row) == 1
            assert sum(i*p for i, p in enumerate(row)) == mean**k
            actual = sum(i*(i-1)*p for i, p in enumerate(row))
            expected = sum(mean**l*pairs*mean**(2*(k-l-1)) for l in range(k))
            assert actual == expected
            second = sum(i*i*p for i, p in enumerate(row))/mean**(2*k)
            assert second == 1+sum(variance*mean**(-l-2) for l in range(k))
            count += 1
    print("PASS", count, "offspring laws and generations by independent convolution")


def scales():
    for N in range(40, 121):
        for n in range((N+3)//4, N+1):
            # Coefficients of log 2 for the separation, entropy and energy tests.
            assert F(3*n, 2)-3*n == -F(3*n, 2)
            assert 2*F(n, N) >= F(1, 2)
            assert F(2*N+8, 4)-F(n, 2) >= 2
            assert F(3, 2)-3*F(1, 2) == 0
            assert F(3, 2)-1 == F(1, 2)
    count = 0
    for N in range(4, 181):
        c = F(13, 7)
        k = 4*c+F(1, 39)
        assert (N+1)//2 - N//4 >= F(N, 4)
        for n in range((N+3)//4, N+1):
            s = F(3, 2)-k/N
            assert F(3*n, 2)-c-s*n > 0
            count += 1
    print("PASS", count, "retained-level and fixed translation loss tests")
    # Test the signed Gaussian change of variables and its minimum on |xd| <= B.
    translations = 0
    for i in range(-53, 54):
        x = F(i, 4)
        for j in range(-9, 10):
            d = F(j, 5)
            assert (x**2-(x+d)**2)/2 == -x*d-d**2/2
            assert -x*d-d**2/2 >= -abs(x*d)-d**2/2
            translations += 1
    print("PASS", translations, "Gaussian translations and scale balances")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    projections()
    conditional_interiors()
    branch()
    scales()
