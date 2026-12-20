"""Exact tests of Amplitude-Response.tex. No PDE or stochastic solver is used."""
from fractions import Fraction as Q
from itertools import product


def sign(x):
    return int(x > 0) - int(x < 0)


def slope(x, y):
    return Q(sign(x)) if x == y else (abs(x)-abs(y))/(x-y)


def flux(d, x):
    return d[0]*max(x, 0)+d[1]*min(x, 0)


def check_secant():
    n = 0
    for u, v in product(map(Q, range(-10, 11)), repeat=2):
        s = slope(u, v)
        assert abs(s) <= 1 and s*(v-u) == abs(v)-abs(u)
        assert 0 <= abs(v)-abs(u)-sign(u)*(v-u) <= 2*abs(v-u)*(sign(u) != sign(v))
        for x, y, h in product(map(Q, range(-4, 5)), map(Q, range(-4, 5)),
                                (Q(1, 3), Q(2), Q(7, 2))):
            change = abs(s-slope(x, y))
            assert change <= 2*((abs(u)<=h)+(abs(v)<=h))+4*(abs(u-x)+abs(v-y))/h
            if abs(u) > h and abs(u-v) < h:
                assert s == sign(u) == sign(v)
            n += 1
        for d in ((1, 1), (2, 7), (9, 1)):
            for e in ((Q(1, 2), -Q(1, 4)), (0, 1), (2, 2)):
                a, b = d[0]+e[0], d[1]+e[1]
                coef = (a+b+(a-b)*s)/2
                assert min(a, b) <= coef <= max(a, b)
                assert flux((a, b), v)-flux(d, u) == coef*(v-u)+flux(e, u)
    print("PASS", n, "secant changes and", 21**2*9, "two-parameter flux differences")


def laplace(x):
    return [x[(i+1) % len(x)]+x[i-1]-2*t for i, t in enumerate(x)]


def advance(x, y):
    return [v+w/13 for v, w in zip(x, laplace(y))]


def tangent():
    # For the explicit heat recurrence with signed contrast, values are polynomials
    # of degree at most n through n steps as long as no active sign changes.
    # Interpolate independently from symmetric rational nodes.
    trials, outputs = 0, 0
    n = 6
    for start in product((-7, -2, 1, 4), repeat=4):
        x = list(map(Q, start))
        p = [Q(0)]*4
        r = p.copy()
        signs = []
        for _ in range(n):
            assert all(x)
            signs.append(list(map(sign, x)))
            r = advance(r, [v+sign(z)*w for v, z, w in zip(r, x, p)])
            p = advance(p, [v+abs(z) for v, z in zip(p, x)])
            x = advance(x, x)
        assert sum(x) == sum(start) and sum(p) == sum(r) == 0
        step = Q(1, 10**12)
        vals = []
        for j in range(-n//2, n//2+1):
            u = list(map(Q, start))
            for expected in signs:
                assert list(map(sign, u)) == expected
                u = advance(u, [v+j*step*abs(v) for v in u])
            vals.append(u)
        # Symmetric difference rules, exact for polynomials through degree six.
        for i in range(4):
            v = [u[i] for u in vals]
            first = sum(a*b for a, b in zip(v, (-1, 9, -45, 0, 45, -9, 1)))/(60*step)
            second = sum(a*b for a, b in zip(v, (2, -27, 270, -490, 270, -27, 2)))/(180*step**2)
            assert v[3] == x[i] and first == p[i] and second == 2*r[i]
            outputs += 1
        trials += 1
    print("PASS", trials, "discrete heat recursions,", outputs, "first and second derivative pairs")


def curvature():
    assert 2*Q(2509, 10000)-Q(1, 2) == Q(9, 5000)
    assert 2*Q(2742, 10000) == Q(1371, 2500)
    for j in range(2, 20):
        r, s = Q(2)**(-4*j), Q(2)**(-5*j)
        assert s*s == r*r*Q(2)**(-2*j)
        for k in (Q(2509, 10000), Q(2742, 10000)):
            for t in (s, -s):
                assert k*(r+t)**2-k*r**2 == 2*k*r*t+k*t**2
    print("PASS derivative gap and 72 two-sided increments")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    check_secant()
    tangent()
    curvature()
