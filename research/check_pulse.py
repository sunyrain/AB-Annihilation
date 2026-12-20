"""Exact checks of the estimates and the white-noise example in Pulse-Response."""
from fractions import Fraction as Q
from itertools import product


def powers():
    count = 0
    for p, tilt, j0, eta in product(range(4, 66, 2), (Q(i, 64) for i in range(9)),
                                    (1, 2, 10, 38, 100), (Q(1, 50), Q(1, 20), Q(1, 5))):
        assert 1/(1-eta) < Q(3, 2)
        for inv in (Q(1, 2), Q(1, 2)+eta):
            assert 3*inv-1-2*inv == inv-1
        assert Q(4, p)-2 <= -1
        # J0=Ap, M=(Ap)^8. Last power of p in the centered sum.
        assert 5+8*(-1+2*tilt) <= -1
        assert 8*(2+2*tilt) <= 18
        assert 8*(1+2*tilt)+j0 <= 18+j0
        assert 5+8*2*tilt <= 18+j0
        assert Q(1, 2)-tilt >= Q(3, 8)
        assert Q(1, p-1)-Q(1, 2*p) > 0
        count += 1
    print("PASS weighted moments, dual exponents and early strips:", count)


def response():
    count = 0
    for b, k, a, z in product(range(1, 7), (Q(i, 4) for i in range(1, 25)),
                               (Q(2)**i for i in range(-4, 5)),
                               (Q(1), Q(5, 4), Q(2), Q(7), Q(2)**20)):
        t = a*z
        u = min(t, 2*a)
        length = u-a
        x, y = (b*t+(k-b)*v for v in (a, u))
        if k == b:
            direct = 6*length**2/(2*b*t)**4
        else:
            direct = (1/(2*x)**2+1/(2*y)**2-2/(x+y)**2)/(k-b)**2
        stable = length**2*(x*x+4*x*y+y*y)/(4*x*x*y*y*(x+y)**2)
        assert stable == direct >= 0
        assert 6*length**2/(2*max(x,y))**4 <= stable <= 6*length**2/(2*min(x,y))**4
        count += 1
    print("PASS heat response and two-sided variance bounds:", count)


def split():
    # Use powers of two with integer exponents to check both geometric tails.
    count = 0
    for e, b, j in product(range(1, 9), range(1, 9), range(1, 18)):
        source = Q(1, 2)**((e+b)*j)
        scale = Q(1, 2)**(e*j)
        terms = [min(Q(2)**(-e*i), source*2**(b*i)) for i in range(-1, 55)]
        assert max(terms) == scale
        assert sum(terms) <= scale*(1/(1-Q(1, 2)**e)+1/(1-Q(1, 2)**b))
        count += 1
    print("PASS dyadic splits:", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    powers()
    response()
    split()
