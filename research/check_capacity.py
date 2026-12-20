"""Rational checks for Capacity-Limit.tex.

Finite cyclic walks test the signs, costs and stopped comparisons. Integer
powers test the scalar identities. These examples do not prove concentration,
the continuum construction or convergence of the particle system.
"""
from fractions import Fraction as F
from itertools import product

ZERO = F(0)


def add(*vs):
    return tuple(sum(q) for q in zip(*vs))


def sub(v, w):
    return tuple(x-y for x, y in zip(v, w))


def heat(v):
    return tuple(F(x*2 + v[i-1] + v[(i+1) % len(v)], 4)
                 for i, x in enumerate(v))


def potential(v, n):
    h = (ZERO,)*len(v)
    for _ in range(n):
        h = add(h, v)
        v = heat(v)
    return h, v


def powers():
    R, r = F(5, 6), F(1, 8)
    assert 2*R-2 == -F(1, 3)
    assert 3*R-2 == F(1, 2)
    assert 3+3*r-4 == -F(5, 8)
    assert r-1 < 0
    assert 2*R-2-r < 0
    for p in (2, 3, 4):
        assert 2-p*F(2, p) == 0
        assert F(1, 2)-F(2, p) <= 0
        assert 1-F(1, p)-F(3, 4) <= 0
        assert -2+3-2 == -1  # signed bracket before D
    print("PASS separation, averaging, observation and scaling exponents")


def gamma(p, c, g, delta, r):
    # Direct integral above the larger of the two cutoffs.
    x = max(ZERO, r)/g
    lower = max(delta, x)
    return (p*c*lower**(1-p)/(p-1) - x*c*lower**(-p))


def source():
    count = 0
    for p, c, g, d, r in product((2, 3, 4), (ZERO, F(3, 8), F(5, 2)),
                                  (F(1, 9), F(1, 2), F(7, 6)),
                                  (F(1, 4), F(2, 3), F(2)),
                                  (F(j, 10) for j in range(-12, 49))):
        a = c*g**(p-1)/(p-1)
        m = p*c*d**(1-p)/(p-1)
        value = gamma(p, c, g, d, r)
        branch = m-c*d**(-p)*max(ZERO, r)/g if r <= g*d else a*r**(1-p)
        assert ZERO <= value == branch <= m
        b = F(9, 5)
        assert gamma(p, c*b**p, g, d*b, r*b) == b*value
        if r >= 0:
            assert gamma(p, c, g, d/2, r+g*d) <= value <= gamma(p, c, g, d/2, r)
        if r > 0:
            assert value <= a*r**(1-p)
        if c > 0:
            assert (p*g*d/(p-1))*(1-F(1, p)) == g*d
            assert gamma(p, c, g, d, g*d) == a*(g*d)**(1-p)
        count += 1
    print("PASS", count, "source, truncation, amplitude and threshold cases")


def green():
    n, m = 4, 5
    G = potential((1,)+(0,)*(n-1), 2*m)[0][0]
    H0 = potential((1,)+(0,)*(n-1), m)[0][0]
    assert 0 < H0 < G
    count = contacts = 0
    for u, z in product(product((F(-1, 2), ZERO, F(2), F(7)), repeat=n),
                        product((ZERO, F(1), F(5)), repeat=n)):
        def correction(w):
            charged = tuple(min(a, max(ZERO, b)/G) for a, b in zip(z, w))
            corr, avg = potential(charged, m)
            return charged, corr, avg

        new = tuple(u[(i+1) % n]+F(i-1, 3) for i in range(n))
        d, C, smooth = correction(u)
        _, Cp, _ = correction(new)
        assert sub(heat(C), C) == sub(smooth, d)
        V = sub(u, C)
        Vp = sub(new, Cp)
        # One time interval with generator P-I. Keep the time change of C.
        delta = sub(new, heat(u))
        rhs = add(sub(delta, z), sub(z, d), smooth, sub(C, Cp))
        assert sub(Vp, heat(V)) == rhs
        for y, x, loc, v in zip(z, d, u, V):
            if y > x or loc < 0:
                assert v <= max(ZERO, loc)*(G-H0)/G
                contacts += 1
        count += 1
    print("PASS", count, "Green identities and", contacts, "contact bounds")


def optimum(field, t):
    vals = [(ZERO,)*len(field)]
    for _ in range(t):
        vals.append(tuple(max(ZERO, x) for x in add(field, heat(vals[-1]))))
    return vals


def choose(policy, active, inactive):
    return tuple(a if value > 0 else b for value, a, b in zip(policy, active, inactive))


def delay():
    n, t, m = 4, 5, 3
    count = interrupted = 0
    for xi in product((-8, -2, 0, 2, 11), repeat=n):
        z = tuple(-x if x < -3 else 0 for x in xi)
        a = add(xi, z)
        h, smoothed_a = potential(a, m)
        smoothed = sub(smoothed_a, z)
        true = optimum(xi, t+m)
        policy = optimum(smoothed, t)
        # Upon a policy stop, delay by at most m steps, stopping at a mark.
        gain = residual = partial = (ZERO,)*n
        for _ in range(m):
            partial = add(a, heat(partial))
            gain = choose(z, (ZERO,)*n, add(a, heat(gain)))
            residual = choose(z, partial, heat(residual))
            assert add(gain, residual) == partial
        assert partial == h
        # Continue the smoothed policy before applying the delay.
        delayed, cost = gain, residual
        for j in range(t+1):
            if j:
                delayed = choose(policy[j], add(xi, heat(delayed)), gain)
                cost = choose(policy[j], heat(cost), residual)
            assert sub(delayed, policy[j]) == sub(h, cost)
            assert all(x >= y for x, y in zip(true[j+m], delayed))
            neg = max(ZERO, -min(h))
            assert all(x <= y+w+neg for x, y, w in zip(true[j], policy[j], h))
            if not any(z):
                assert cost == (ZERO,)*n
            interrupted += sum(y != 0 for y in cost)
            count += 1
    print("PASS", count, "delayed policies with", interrupted, "nonzero terminal terms")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    powers()
    source()
    green()
    delay()
