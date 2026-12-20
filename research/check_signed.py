"""Rational checks for the scalar inequalities in Signed-Time.tex.

The spectral theorem, the particle-limit inputs and analytic estimates in
the three notes are outside the scope of this file. The only rounded
transcendental estimates needed below are 3 < pi < 22/7 and
log(x) >= 1-1/x for x >= 1.
"""
from fractions import Fraction as Q


def add(*ps):
    return tuple(sum(p[i] for p in ps if i < len(p)) for i in range(max(map(len, ps))))


def mul(*ps):
    value = (1,)
    for p in ps:
        out = [0] * (len(p) + len(value) - 1)
        for i, a in enumerate(value):
            for j, b in enumerate(p):
                out[i+j] += a*b
        value = tuple(out)
    return value


def check_polynomials():
    h = (1, 0, -Q(1, 3))
    l = (1, 0, Q(1, 3))
    j = (0, -Q(2, 3))
    z = (0, 1)
    v = (1, 0, -1)
    assert add(mul(h, h), mul((-1,), v, l)) == (0, 0, 0, 0, Q(4, 9))
    an = add(mul(l, z), j)
    bn = add(mul(l, l), mul((-1,), j, j))
    assert an == (0, Q(1, 3), 0, Q(1, 3))
    assert bn == (1, 0, Q(2, 9), 0, Q(1, 9))
    assert not any(add(mul(an, an), mul(bn, v), mul((-1,), h, h)))
    # On |z|<=1, beta = bn/h is at most (4/3)/(2/3).
    assert sum(bn) == Q(4, 3)
    assert sum(h) == Q(2, 3)


def check_local():
    m, r = 96, Q(1,17)
    assert r**2*(1+Q(9,4)*(m+1)) <= Q(7,8)**2
    assert 20*m*r*r <= 7


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_polynomials()
    check_local()
    n, j, delta = 4096, 40, Q(1, 8)
    p, lam = 1 + Q(1, n), Q(j, j + 1)**n
    C = Q(n, j)  # lambda^(1-p) = (j+1)/j
    assert C == Q(512, 5) and C < Q("10.12")**2
    assert 1 < p < 2 and 0 < lam < Q("1.19e-44") < Q(".001")
    assert 2 < Q("1.001")**n
    K = 5 * 10**82
    assert 3 * 10**53 < K  # The spectral estimate is stronger than needed here.

    Q0, threshold = Q(43, 200), Q("1.431")
    beta1, beta2 = Q(49, 50), Q(9993, 10000)
    eps, h = Q(".0017"), Q(3, 50)
    assert 1 + 2 * Q0 < p + 2 * Q0 < threshold
    assert 2 * (1 + 8 / (1 - beta2))**2 * (threshold / 2)**96 < eps**2
    assert (1 / beta1)**(n + 1) < Q("1.021")**n
    loss = (2 * threshold / Q0 * Q("1.021") * (1 / beta1 - 1) /
            (1 - beta1 / beta2) * (eps + delta / 2)**2)
    assert loss < h

    early = (6 * delta**2 * K * Q("1.001") * Q("1.19e-44")**2 /
             (16 * 9 * (p - 1) * (2 * Q(".999"))**4))
    assert early < Q(1, 800)**2
    c, d = 2 - 4 * h, Q(1, 3) + 2 * h
    assert c == Q(44, 25) and d == Q(34, 75) and c > d * delta
    signed = (c * delta * Q("10.12") / 4 +
              d * delta**2 * C / 4 * c / (c - d * delta))
    margin = 1 - 4 * h - signed
    assert margin > Q(".016")
    assert delta * (1 + Q("10.12") / 2) < Q(".76")
    assert (c + 2 * Q(".76") * d) * Q(4, 800) + d * Q(4, 800)**2 < Q(".016")
    assert (2 + Q(".76")) / 4 + Q(1, 800) < Q(".7")
    print(f"PASS delta <= {delta}, exceptional cost bound ~ {float(loss):.9g}, "
          f"early squared bound ~ {float(early):.9g}, "
          f"absorption margin bound ~ {float(margin):.9g}")


if __name__ == "__main__":
    main()
