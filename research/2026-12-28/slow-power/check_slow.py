"""Exact, finite audit of the elementary parts of Slow-Phase-Exponent.
All arithmetic below is integral or rational. No PDE input is inferred from samples.
Run Python 3.10+ with assertions enabled.
"""
from fractions import Fraction as F
from itertools import combinations

assert __debug__
one = F(1)
half = F(1, 2)
quarter = F(1, 4)


def exponents(d, k):
    """(17)-(20), (22), (29): powers of lambda. Ignore fixed log powers."""
    a, b = F(d, 4), one - F(d, 4)
    assert 2 - F(d, 2) == 2*b
    assert 4*b - 4 + d == 0                    # squared Cameron-Martin cost
    assert 2 - 2*b == F(d, 2)                  # one-point Markov power
    assert F(d, 2) / (2*b) == F(d, 4-d)       # premium exponent
    assert 0 < k < half
    premium = 2*b*k
    assert b > premium and one > 2*k
    assert 4*k < 2 and half + 2*k < 2         # t0 and sqrt(lambda*t0)
    if d >= 2:
        assert 2*b-1 > -1
        assert min(1, 2*b) > 2*premium
        assert 2*premium-2*b == -2*b*(1-2*k)
    grad = premium - k
    assert grad == k - 2*a*k
    assert 2*premium-(1+2*grad) == 2*k-1
    assert ((2*k-1) < -2*k) == (k < quarter)
    assert b + k*(F(d, 2)-2) == b*(1-2*k) > 0
    return d, b, F(d, 8), a


def check_pairs():
    n = 0
    for i, j in combinations(range(1, 81), 2):
        x0 = quarter + F(i, 324)
        x = quarter + F(j, 324)
        eta = min(F(1, 8), (x-x0)/(4*x0), (3*quarter - F(3, 2)*x)/(4*x))
        assert quarter < x0 < x < half
        assert 0 < eta < quarter
        assert x0 * (half+eta) < x/2
        assert x*(F(3, 2)+2*eta) < 3*quarter
        assert x < half and 2*(x+x0)>1
        assert 3*quarter - x > x*(half+2*eta)
        assert -(2*x0) < 2*x - 1 < 0
        n += 1
    return n


def threshold(s):
    b = max(F(1, 8), (1-s)/4)
    assert b == min(half, max(quarter, (one-s)/2))/2
    assert b == max(quarter, (one-s)/2)/2
    if s < half:
        k = (1-s)/2 - F(1, 1000)
        assert 0 < k < half and 1-2*k > s
        assert k/2 == b - F(1, 2000)
    if s > 0:
        xi = 2*b + (half-2*b)/500
        assert quarter < xi < half and 1 - 2*xi < s
        assert b < xi/2 <= b+F(1, 4000)
    return b


def layers():
    # For any values satisfying the inequalities, evaluate the worst endpoints.
    e = F(1, 10)
    def low(v):
        return (v-e)*4/5
    def high(v):
        return v*5/4+e
    assert low(4-e)-e > 2 and high(6+e)+e < 9
    assert low(20) > 7 and high(20) < 26 and low(40) > 31
    assert low(40)-high(20)-e >= 4
    assert 7-e > 6
    for I in [F(1, 101), F(2), F(2000, 37)]:
        for width in [one, F(1, 30), F(100)]:
            k = width/(2*I)
            assert I*k*k - width*k == -width**2/(4*I)
            for step in range(-10, 11):
                v = k+F(step, 10)
                assert I*v*v - width*v + width**2/(4*I) == I*(v-k)**2


def geometry():
    # Test every admissible placement of two outer centers in a 64-cell block.
    # It suffices to check the extremal positions of the two slow paths.
    n = 0
    for left, mid, right in combinations(range(64), 3):
        if mid-left < 12 or right-mid < 12:
            continue
        assert left+2 < mid-8 and mid+8 < right-2
        assert mid-128 < left-2 and right+2 < mid+128
        n += 1
    return n


def main():
    for d in (1, 2, 3):
        results = set(exponents(d, F(k, 1024)) for k in range(1, 512))
        assert len(results) == 1
        print("d, beta, sign upper power, mass power", *results.pop())
    print("barrier powers: 1533 exact checks")
    layers()
    print("layer endpoints and completed squares: pass")
    print("nested exponent pairs:", check_pairs())
    print("outer and middle positions:", geometry())
    y = [threshold(F(i, 512)) for i in range(1025)]
    assert all(x >= z for x, z in zip(y, y[1:]))
    assert y[0] == quarter and y[256] == F(1, 8) == y[-1]
    print("threshold powers: 1025 points, b(0) = 1/4, b(1/2) = b(2) = 1/8")
    print("Finite scalar checks only. Analytic and probability inputs require review.")


if __name__ == "__main__":
    main()
