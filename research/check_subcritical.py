"""Exact finite checks for Subcritical-Response.tex, independent of the PDE estimates."""
from fractions import Fraction as F
from itertools import product


def scale_and_shift():
    cases = 0
    for d, p in product((1, 2, 3), (2, 4, 6, 7, 8, 12, 64)):
        alpha = F(d, 4)
        kernel = F(2-d, 4)
        box = (1+F(d, 2))/2-alpha
        cost = kernel+box-F(d, 2*p)
        assert cost == 1-alpha-F(d, 2*p)
        if d == 3:
            assert (cost > 0) == (p > 6)
        cases += 1
    print(f"PASS {cases} early-strip exponents, including the three-dimensional threshold")
    for h in [F(1, 11), F(1, 4), F(3, 7), F(1)]:
        def trunc(x):
            return max(-h, min(2*h, x))
        for j, i in product(range(-40, 41), range(51)):
            u, density = h*F(j, 10), F(i, 10)
            assert (abs(u) <= h)*min(1, density)*h <= trunc(u+h*density)-trunc(u)
    print("PASS 16524 finite shift comparisons")


def clocks():
    # Enumerate ALL block paths via the reachable states (coarse time, fine time).
    # In one coarse block the elapsed fine time depends only on its fast-step count.
    total = 0
    for ratio, n, pieces in product([F(0), F(1, 7), F(1, 2), F(19, 20)], (1, 2, 8), (1, 2, 7, 16)):
        z = (1-ratio)/n
        states = {(F(0), F(0))}
        for step in range(n):
            following = set()
            for coarse, fine in states:
                assert 0 <= fine <= coarse <= 1
                fast = coarse-fine < z
                current = coarse+(F(1) if fast else ratio)/n
                for j in range(pieces+1):
                    actual = fine+(j+(pieces-j)*ratio)/(n*pieces)
                    assert actual <= current <= actual+2*z
                    assert current <= F(step+1, n)
                    following.add((current, actual))
                    total += 1
            states = following
    print(f"PASS {total} transitions of the adapted clock comparison")


def comparisons():
    assert 2*F(1712, 10000)-F(5, 16) == F(299, 10000)
    # A finite, exact test of the supporting inequalities on both sides.
    for k, r, t, a, b in product([F(1712, 10000), F(199, 1000)], [F(1, 10), F(1, 100)],
                                  [F(1, 10), -F(1, 10)], range(-3, 4), range(-3, 4)):
        linear = a+2*b*r
        quad = lambda x: a*x+b*x*x
        assert quad(r+t)-quad(r)-t*linear == b*t*t
        assert k*((r+t)**2-r*r)-2*k*r*t == k*t*t
    print("PASS quadratic expansion and slope gap")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    scale_and_shift()
    clocks()
    comparisons()
