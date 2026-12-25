# Adapted from Jiangjie Qiu, Density asymptotics for two-species annihilation
# with unequal diffusivities, v2, https://doi.org/10.5281/zenodo.25314881
# CC BY 4.0. The numerical formulas are retained. Local entry points are simplified.
"""Interval verification of the one-dimensional Hermite tail bounds.

Dependencies: Python 3.10+ and python-flint 0.9.0.
Write intervals.csv for orders 1..128 and bounds.txt for the two tails to
--out (default: next to this script). See Appendix B of the paper.
"""
from __future__ import annotations

import argparse
import csv
import math
from pathlib import Path

from flint import acb, arb, ctx

ROOT = Path(__file__).resolve().parent
CUTOFF = 1024
THRESHOLDS = {
    ("odd", 128): ("0.000020", "0.000903"),
    ("even", 32): ("0.000823", "0.000059"),
}


def moments(n: int):
    """Return (squared Hermite coefficient, I_n, J_n) as real balls."""
    h = (n - 1) // 2
    w = (2 / arb.pi()) * math.comb(2*h, h) / 4**h / (2*h+1)
    if n % 2 == 0:
        w /= n

    # v=1-z^4 removes the fractional endpoint power at v=1.
    def integrand(z, analytic):
        v = 1 - z**4
        b = 1 + n*v
        # f = (1-v^2)^{3(n-1)/4} sqrt(1+v).
        r = (1+v).sqrt(analytic=analytic)
        base = z**3 * r * r.sqrt(analytic=analytic)
        f = base**(n-1) * r
        D = (6*n) * z**3 * f / (b*b*b.sqrt(analytic=analytic))
        if n % 2:
            a = b/(n+1)
            R = 1 + a*(1 + a*(4 - 8*a))/3
        else:
            a = b/(n*(1+v))
            r0 = a.sqrt(analytic=analytic)
            R = 1 + a*(1+2*r0)/(3*(1+r0)**2)
        # On the real axis both factors are real. One complex quadrature
        # returns the two independent integrals in its two components.
        return D * (1 + acb(0, 1)*R)

    z = acb.integral(integrand, 0, 1, depth_limit=256)
    I, J = z.real, z.imag
    if not (I.is_finite() and J.is_finite()):
        raise ArithmeticError(f"non-finite integral at {n}")
    target = arb(10)**(-24 if n <= 128 else -10)
    if not (I.rad() < target and J.rad() < target):
        raise ArithmeticError(f"insufficient precision at {n}: {I}, {J}")
    return w, I, J


def tail_remainders():
    """Return upper bounds for orders strictly larger than CUTOFF."""
    L = CUTOFF
    assert L >= 128 and L % 2 == 0
    b = arb("0.596")
    c = (2/arb.pi())**3
    co = (c*(L+1)/L).sqrt()
    ce = (c*(L+2)/L).sqrt() * (L+2)/(L+1)

    def U(j, a):
        # Midpoint integral bound, sum n^(-j/2) over n=a+1,a+3,...
        return 1/(arb(a).sqrt()**(j-2)*(j-2))

    return {
        "odd": (co*b*b*U(5,L), co*(b*U(4,L)+(arb("1.51")-b*b)*U(5,L))),
        "even": (ce*(U(5,L+1)+2*U(7,L+1)), ce*(b*U(6,L+1)+(1-b*b)*U(7,L+1))),
    }


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT)
    target = parser.parse_args().out
    target.mkdir(parents=True, exist_ok=True)
    ctx.prec = 128
    tails = {key: [arb(0),arb(0)] for key in THRESHOLDS}
    with (target / "intervals.csv").open("w", newline="", encoding="ascii") as out:
        writer = csv.writer(out)
        writer.writerow(("n","w","I","J","parallel_variance","orthogonal_variance"))
        for n in range(1,CUTOFF+1):
            if n == 129:
                ctx.prec = 76
            w,I,J = moments(n)
            par = w*(I-(n%2))**2
            perp = w*(J-I*I)
            if n <= 128:
                writer.writerow([n] + [x.str(30) for x in (w,I,J,par,perp)])
                out.flush()
            for key,pair in tails.items():
                if key[0] == ("odd" if n%2 else "even") and n > key[1]:
                    pair[0] += par
                    pair[1] += perp
    rem = tail_remainders()
    lines = [f"Finite sums through {CUTOFF}; analytic remainders above {CUTOFF}.",
             "Each pair is ordered as conditional mean variance, orthogonal variance."]
    for key,pair in tails.items():
        uppers = [a+b for a,b in zip(pair,rem[key[0]])]
        wanted = THRESHOLDS[key]
        if not all(upper < arb(limit) for upper,limit in zip(uppers,wanted)):
            raise ArithmeticError(f"tail bound failed: {key}, {uppers}")
        lines.append(f"{key[0]} n > {key[1]}: checked < {wanted[0]}, {wanted[1]}")
        lines.append("  upper-bound enclosures: " + ", ".join(x.str(15) for x in uppers))
    text = "\n".join(lines) + "\n"
    print(text, end="")
    (target / "bounds.txt").write_text(text, encoding="ascii", newline="\n")


if __name__ == "__main__":
    main()
