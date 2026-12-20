"""Exact checks for the scalar implications of Local-Deficit.tex.

Fractions are used for every decision. Tests of rational formulas at a
finite grid are regression tests. The ODE identities, parabolic estimates,
noise coupling and particle limit still require analytic review.
"""
from fractions import Fraction as Q
from itertools import product


def profile():
    # Algebra after substituting u = tanh(w), w' = 2/(1+2a^2).
    for a, u in product((Q(i, 7) for i in range(-6, 7)), repeat=2):
        z = (a + u)/(1 + a*u)
        du = 2*(1-u**2)/(1+2*a**2)
        dz = (1-u**2 + (1-a**2)*du)/(1+a*u)**2
        assert dz == 3*(1-u**2)/((1+2*a**2)*(1+a*u)**2)
        dh_over_h = 2*(a-u)/(1+2*a**2) - (u+a*du)/(1+a*u)
        assert a == z + (1-z**2)*dh_over_h/dz
        assert (1-z**2)/dz == (1-a**2)*(1+2*a**2)/3
        assert 1-a**2 - (1-z**2)/dz == Q(2, 3)*(1-a**2)**2
    r, m = Q(1, 7), 96
    assert r**2*(1 + 3*Q(m+1, 8)) < Q(7, 8)**2
    assert Q(1, m+1) + Q(3, 2) < Q(8, 5)
    assert Q(16, 5)*m*r**2 <= 7


def quotients(p):
    a, q, cap = Q(6, 5), Q(1, 10**5), Q(1, 5000)
    lam, eta = Q(67, 100), Q(1, 1000)
    # The old contribution is integrated against x^(-4/5).
    assert 2*(8*Q(7, 6))**2 < 15**2 and a-2 == -Q(4, 5)
    cost = 15*Q(151, 200)**48
    assert q + 20*cost**2 + 4*cost < cap
    assert a+cap/eta <= Q(3, 2) and p+2*cap < Q(3, 2)*lam
    assert (p+cap)**2/(4*(2*lam-1)) + a*cap + cap**2/eta < 1
    for u, v in product((Q(i, 10) for i in range(11)), repeat=2):
        for g, j in ((Q(2, 7), Q(9, 5)), (1, 1), (Q(13), Q(1, 9))):
            extra = (g*u+j*v)*(g*u**2+j*v**2)-g*j*u*v*(u+v)**2
            assert extra == ((g*u**2-j*v**2)**2 + g**2*u**3*(1-u) +
                             j**2*v**3*(1-v) + g*j*u*v*(u*(1-u)+v*(1-v))) >= 0
        assert ((1-lam)*(u-v)**2 + lam*u*v*(u+v)**2 - u*v*(u**2+v**2) ==
                (1-lam)*(1-u*v)*(u-v)**2 + (4*lam-2)*u**2*v**2)
    loss, gain = Q(3, 2)-lam-eta/2, Q(3, 2)+eta/2
    assert loss == Q(".8295") and gain == Q("1.5005")
    assert gain/loss < Q("1.346")**2
    print(f"PASS heat-potential cap bound ~ {float(q+20*cost**2+4*cost):.9g}")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    n, j = 8192, 120
    p, lam, C = 1+Q(1, n), Q(j, j+1)**n, Q(n, j)
    profile()
    quotients(p)
    assert 1 < p <= 2 and 2 < Q("1.001")**n
    assert 0 < lam < Q("3e-30") < Q(".001")
    K, r = 3*10**53, Q(1, 7)
    early = (6*r**2*K*Q("1.001")*Q("3e-30")**2 /
             (16*9*(p-1)*(2*Q(".999"))**4))
    assert early < Q(1, 600)**2
    assert C < (2*(Q(".734")/r-1))**2
    assert Q(".734")*Q("1.346") < Q(".99")
    assert (1+Q("1.346"))/6 < Q(".4")
    print(f"PASS ratio <= 4/3, early squared bound ~ {float(early):.9g}, "
          "contraction <= 0.16")


if __name__ == "__main__":
    main()
