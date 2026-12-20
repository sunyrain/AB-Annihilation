"""Outward-rounded scalar checks for Phase-Fraction.tex.

Run with the pinned Python-FLINT. The only file input is the certified
128-row Hermite table of the main manuscript. No PDE estimate is automated.
"""
import argparse
import csv
from pathlib import Path
from fractions import Fraction as F
from math import comb

from flint import arb, ctx

ctx.prec = 192
pi = arb.pi()
mu2 = 2 / pi
phi0 = 1 / (2*pi).sqrt()


def phi(x):
    return phi0*(-x*x/2).exp()


def balance_rows():
    """A right sum for I_2 and the two low-dimensional lower bounds."""
    assert phi0 > arb(".398") and phi(arb(".1")) > arb(".396")
    assert (1 + 2 - arb(2).sqrt())/2 < arb(".8")
    for d, threshold, m2, denom in [(1, ".33", ".8", 1250), (2, ".58", ".5", 250)]:
        half = arb(d)/2
        total = arb(0)
        for k in range(1, 33):
            u, v = arb(k-1)/32, arb(k)/32
            monotone = (1-v*v)**(half/2)*(1+v)**(half-1)
            total += ((1+2*u)**(-half)-(1+2*v)**(-half))*monotone
        assert total > arb(threshold)
        lower = arb(".396")*arb(".398")*arb(threshold)**2/(8*pi*arb(m2))
        assert lower*denom > 1
        print(f"PASS d={d} lower sum", total, "phase constant", lower)


def upper_through_nine_tenths():
    """Verify the strict Mills comparison on 330 successive subintervals."""
    assert 17-12*arb(2).sqrt() < arb(".03")
    assert (arb("1.65")/arb(2).sqrt()).erf() > arb(".9")
    # x -> (2 Phi(x)-1)/x is decreasing by monotonicity of phi.
    maximal = arb(0)
    for i in range(330):
        x0, x1 = arb(i)/200, arb(i+1)/200
        left = (x0/arb(2).sqrt()).erf()/x0 if i else 2*phi0
        right = (x1/arb(2).sqrt()).erf()
        upper = 2*left*phi(x0) + right*(right+arb(".03"))
        assert upper < arb(".97")
        if upper > maximal:
            maximal = upper
    print("PASS upper phase comparison on 330 intervals, largest upper bound", maximal)


def check_table(path):
    with path.open(encoding="utf-8") as inp:
        rows = list(csv.DictReader(inp))
    assert len(rows) == 128
    data = []
    for n, row in enumerate(rows, 1):
        assert int(row["n"]) == n
        if n % 2:
            continue
        w, i, j = (arb(row[key]) for key in ("w", "I", "J"))
        assert w.overlaps(mu2*comb(n-2, n//2-1)/(2**(n-2)*n*(n-1)))
        assert i > 0 and j > i and 1-2*i+j > 0
        data.append((n, w, i, j))
    return data


def spectral_certificate(data, radius, c, eta, ell2, ell4, bound, denom):
    """The heat angle, lower spectral endpoints and secant estimates."""
    b0 = 1-radius
    assert 6*c*b0-b0*b0-c*c > 0 and 6*c > 2
    assert 1 < c < 3 and eta*(c*c-1) > radius*radius
    total = -mu2*eta/(1-eta)
    rest = 1-mu2
    for n, w, i, j in data:
        k = eta*(n-1)
        u, v, t = 1-radius**2+k*c*c, 1+k, 1+3*k*c
        ell = ell2 if n == 2 else ell4
        assert 0 < ell < v < u < t
        assert 9*(u-ell)*(v-ell) > (t-ell)**2
        rayleigh = u*j+v*(1-2*i+j)-2*t*(j-i)
        assert ell < rayleigh < u
        total += w*(1-(u+ell-rayleigh)/(u*ell))
        rest -= w
    assert rest > 0
    total -= (1/ell4-1)*rest
    assert total > bound
    gain = arb(".396")*arb(".398")*4*(1-9*radius**2/8)*bound/(2*eta*(6*c-2))
    assert gain*denom > 1
    print("PASS d=3 spectral certificate at", radius, "margin", total,
          "phase constant", gain)


def cdf_checks():
    """Averaging operator A f = E f gives an exactly soluble implicit CDF."""
    # v = X + r m + r^2(v - E v), with E v = r m and m = E |v|.
    # At level x, the inverse is x - r mu - r^2 x - r^3 mu^3/2 + O(r^4).
    # The cubic CDF coefficient is phi(x)*[-mu^3/2 - mu*x^2
    #                                          + (1-x^2)*mu^3/6].
    for i in range(-12, 13):
        x = arb(i)/4
        mu = mu2.sqrt()
        # Under scalar regression, A is expectation over a fresh independent input.
        # P = mu, H = mu - a*mu, so H=fresh mu. The fresh T of G is -G.
        # W=fresh G - a*x, T H=fresh zero at independent inputs.
        p = mu
        # Root q=x-r A|V|+r^2 T V. At the observation T G=-x, T H=mu.
        p2 = x
        bulk = mu - mu
        surface = phi0*mu**2
        coefficient = -(bulk+surface)-x*p*p2+(1-x*x)*p**3/6
        assert coefficient.overlaps(-mu**3/2 - mu*x*x + (1-x*x)*mu**3/6)
    # Verify the interpolation weights for the three coefficients, using
    # the difference from the Gaussian CDF at r, 2r and 3r.
    for i, row in enumerate(((18, -9, 2), (-15, 12, -3), (3, -3, 1)), 1):
        for j in (1, 2, 3):
            assert sum(F(a*k**j, 6) for k, a in enumerate(row, 1)) == int(i == j)
    assert arb(1).exp()**(arb(1)/4)/pi < arb(1)/2
    print("PASS 25 scalar CDF levels and all nine interpolation entries")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moments", type=Path,
                        default=Path(__file__).resolve().parents[1]/"calculations/tail/intervals.csv")
    data = check_table(parser.parse_args().moments)
    balance_rows()
    upper_through_nine_tenths()
    spectral_certificate(data, arb(1)/2, *map(arb, ("2.9", ".10", ".953", ".962", ".0245")), 300)
    spectral_certificate(data, arb(7)/13, *map(arb, ("2.69", ".11", ".933", ".949", ".0021")), 4000)
    cdf_checks()
