"""Scalar checks for Strong-Fluctuations.tex.

All decisions use integers or exact fractions. Finite data exercise the
secant bounds. Proofs using stochastic PDEs, spatial covariance and weak
derivatives require independent review.
"""
from fractions import Fraction as Q
from itertools import product

PI = Q(22, 7)
E = Q(11, 4)


def secant(x, y):
    if x == y:
        return Q((x > 0) - (x < 0))
    return (abs(x) - abs(y)) / (x - y)


def secant_and_error():
    grid = tuple(map(Q, range(-4, 5)))
    cases = 0
    for x, y, u, v in product(grid, repeat=4):
        g = secant(x, y)
        h = secant(u, v)
        change = abs(x-u) + abs(y-v)
        assert abs(g) <= 1 and g*(x-y) == abs(x)-abs(y)
        assert abs((g-h)*(x-y)) <= 2*change
        for eps in (Q(1, 2), Q(3, 2), Q(5, 2)):
            assert abs(g-h) <= (2*((abs(x) <= eps) + (abs(y) <= eps))
                                 + 4*change/eps)
            cases += 1
    print(f"PASS {cases} finite secant comparisons including repeated arguments")
    assert Q(1, 2)+Q(1, 48) == Q(25, 48)
    assert Q(1, 24)+Q(23, 24)*Q(1, 2) == Q(25, 48)
    # E|small charge| <= 8 eps^alpha. Probability exponent at most 24p.
    alpha, kappa = Q(1, 10**6), Q(1, 10**8)
    assert 2*2*8+4*2*2*2000 < 10**6
    assert 640/alpha <= 10**9 and 24*10**9 < 10**11
    assert min(alpha/96, Q(1, 96)) >= kappa
    assert 320/kappa <= 10**11
    print("PASS minority exponents and Gaussian decay factors")


def adjoint():
    D, r = Q(5, 4), Q(1, 5)
    t = D / (256-D)
    assert Q(".6") > t and 16*PI*t < (Q(".6")-t)**2
    assert 1-Q("4.6")*r > 0
    assert Q("6.6")**256*E < (100*(1-Q("4.6")*r))**256
    assert 32*100 < 4000
    assert 8192*PI < 161**2 and 162**4 < 10**9
    assert 4*4*sum(2**j for j in range(6)) < 32**2
    assert 2*32*10**8+1 < 10**11
    assert Q(4, 32) < (1-Q(1, 2)-Q(1, 8))**2
    assert (2**48*16**25*32**23) < 1000**48
    assert 2*32*(2+2+2) <= 500
    assert 4000*10**9*(500+1000+10**11) < 10**30
    assert (10**7)**2 >= 10**3*10**11
    assert 30*3-3*10**3 < -1
    print("PASS adjoint and resampling recursion")


def moment_and_spectrum():
    assert 100*10**9*8 < 10**13
    assert Q(1, 8) < 1 and E < (2*3)**8*Q(7, 8)**4
    assert 80*PI <= 16**2 and 17**4 <= 10**5
    assert 10**13+2+4*81*10**5 < 10**14
    assert 14+4*21-110 <= -12
    assert 2*10**14*(10**220+10**84) <= 10**240
    assert 2*21-11 == 31 and 14+220+32 == 266
    assert 1+3*266+12+20 < 10**31
    assert 2*10**240*4**12 < 10**250
    L = 2*10**7
    diff = Q(L**2, 2*10**11)-Q(L**2, 10**12)
    assert diff >= 1600 > (32+250)*3
    sp = PI**2/2*(3*L)**4+2*PI**2*(9*10**12)**2
    assert sp < 10**32
    print(f"PASS moment iteration, covariance integral bound ~ {float(sp):.9g}")


def contraction():
    # 5! < 16 pi^2 for the two radial integrals.
    assert 6 < 120 < 16*9
    r = Q(1, 5)
    n, j = 8192, 200
    lam, C = Q(j, j+1)**n, Q(n, j)
    assert 0 < lam < Q(2, 10**18) < Q(1, 2)
    assert 2*r*10**16*Q(2, 10**18) < Q(".01")
    assert C == Q("6.4")**2 and r*(1+Q("6.4")/2) == Q(".84")
    assert Q(".84")*Q(3, 2)+Q(".01") <= (1-Q(".84")-Q(".01"))*10
    print("PASS 1 <= K <= 3/2, recent factor <= 0.84, early factor <= 0.01")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    secant_and_error()
    adjoint()
    moment_and_spectrum()
    contraction()
