"""Scalar and discrete checks for Slow-Endpoint.tex.

The covariance, regularity, change of measure and limit arguments in the
paper remain analytic. This code uses exact fractions and 192-bit Arb balls.
"""
from fractions import Fraction as F
from itertools import product

from flint import arb, ctx

ctx.prec = 192


def separated_scales():
    # Jensen on the square and splitting the covariance rectangle.
    assert 4/arb(1).exp() < 2
    assert F(6, 2**6-1) < F(1, 10)
    upper = (arb(11)/9).sqrt()*(arb(1)/2 + 1/(4*(2*arb.pi()).sqrt()))
    assert upper < arb(2)/3
    gamma = (arb(3)/2).log()/(18*arb(2).log())
    assert gamma > arb(1)/32
    assert F(1, 32)*F(1, 32) == F(1, 1024)
    # Exact normalized covariance from the double integral, including d=2.
    count = 0
    for d in (1, 2, 3):
        exponent = 2-arb(d)/2

        def primitive(t):
            return t*t.log() if d == 2 else t**exponent/(exponent*(exponent-1))

        unit = primitive(arb(2))-2*primitive(arb(1))
        assert unit >= 1
        for j in range(1, 33):
            h = arb(2)**(-j)
            y = primitive(1+h)-primitive(arb(1))-primitive(h)
            correlation = y/(unit*h**(exponent/2))
            assert correlation > 0 and correlation < 3*h**(arb(1)/4)
            count += 1
    print("PASS", count, "Gaussian covariances, density factor", upper, "power", gamma)


def exponents():
    for d in (1, 2, 3):
        a = F(d, 4)
        b = 1-a
        assert 2*b-2 == -2*a
        assert 1-a*8/7 > 0  # order eight suffices in section 8
        assert 4*b+d-4 == 0  # Cameron-Martin energy
        assert 2*b-2+d == F(d, 2)  # mass upper bound
        assert F(3, 2)-16*b < -F(3, 2)  # short times negligible
        assert F(16*d, 2) == 8*d  # heat kernel ratio
        assert 2*b-2 == -F(d, 2)  # value deficit -> heat average
    assert F(1, 32)-F(1, 4)*F(1, 4) == -F(1, 32)
    # rho <= 1/4. Geometric domination of the Dirichlet remainder,
    # using k^2-1 >= 3(k-1) and the shorter time 1/2.
    ratio = (-3*arb.pi()**2/2).exp()
    assert ratio/(1-ratio) < arb(1)/4
    assert arb(1)/arb(2).sqrt() - arb(1)/4 > arb(".4")
    count = 0
    for j in range(1, 33):
        for k in range(-32, 33):
            delta, x = F(1, j), F(1, j+1)
            z = F(k, 10)
            s = delta**2/F(j)
            assert z*z/(8*delta**2)-(x-z)**2/(4*s) <= F(1, 4)
            count += 1
    print("PASS three dimension balances, Dirichlet tail and", count, "kernel ratios")


def clock_comparisons():
    count = 0
    for n in (1, 2, 5, 9, 17, 64):
        for k in range(n*17+1):
            tau = F(k, 17*n)
            rounded = F((k+16)//17, n)
            for j in range(8):
                slow = F(j, 14)
                end = rounded + slow*(1-rounded)
                assert tau <= end <= 1
                assert end-tau <= F(1, n)+slow
                count += 1
    print("PASS", count, "rounded terminal clocks")


def obstacle():
    # A five-cycle with lazy symmetric kernel. The table at time j+1 is
    # max(H, P table_j). Use the discrete derivative to label the phases.
    def heat(v):
        return tuple((v[(x-1) % 5]+2*v[x]+v[(x+1) % 5])/4 for x in range(5))

    def sub(v, w):
        return tuple(a-b for a, b in zip(v, w))

    def build(h):
        u = h
        rows = []
        for j in range(8):
            pu = heat(u)
            v = tuple(max(a, b) for a, b in zip(h, pu))
            p, n = sub(v, u), sub(v, pu)
            assert sub(p, n) == sub(pu, u)
            assert all(a >= 0 and b >= 0 and a*b == 0 for a, b in zip(p, n))
            assert all(a*(b-c) == 0 for a, b, c in zip(n, v, h))
            if j:
                assert all(a <= b for a, b in zip(p, heat(rows[-1][1])))
                assert all(a <= b for a, b in zip(n, rows[-1][2]))
            rows.append((u, p, n))
            u = v
        return rows

    count = hits = 0
    for initial in product((-1, 0, 1), repeat=5):
        h = tuple(map(F, initial))
        raised = (h[0]+1, *h[1:])
        for (u, p, _), (up, _, np) in zip(build(h), build(raised)):
            diff = sub(up, u)
            assert all(0 <= x <= 1 for x in diff)
            if u[0] == h[0]:
                assert diff[0] == 1
                hits += 1
            assert all(x <= y+z for x, y, z in zip(sub(diff, heat(diff)), p, np))
            count += 1
    print("PASS", count, "obstacle time slices including", hits, "central contacts")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    separated_scales()
    exponents()
    clock_comparisons()
    obstacle()
