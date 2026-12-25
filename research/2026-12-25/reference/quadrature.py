# Adapted from Jiangjie Qiu, Density asymptotics for two-species annihilation
# with unequal diffusivities, v2, https://doi.org/10.5281/zenodo.25314881
# CC BY 4.0. The numerical formulas are retained. Local entry points are simplified.
"""Recompute the mixed sum in Appendix C before 2/pi and the shift using only python-flint.

This portable implementation follows Appendix C of v2.
"""
from concurrent.futures import ProcessPoolExecutor
from math import factorial, prod
import os

from flint import arb, ctx


ORDER = 232
ODD = range(1, 128, 2)
EVEN = range(2, 33, 2)


def nodes(power, orders):
    """Substitute x = 1 - z^l (1 + l (1-z)), including |dx/dz|."""
    for h in range(ORDER):
        z, weight = arb.legendre_p_root(ORDER, h, weight=True)
        z = (1 + z) / 2
        jac = power * (power + 1) * z**(power - 1) * (1 - z)
        x = 1 - z**power * (1 + power * (1 - z))
        # The exponents are multiples of 3/4. Use positive real roots.
        step = (1 - x*x).sqrt().sqrt()**3
        common = weight / 2 * jac * (1 + x).sqrt()
        yield x, {n: common * step**(n - 1) for n in orders}


def coefficient(m, n, k):
    def double_factorial(h):
        return prod(range(h, 0, -2))

    numerator = (-1)**(k + 1) * prod(double_factorial(h)
                                     for h in (m - 2, n - 3, m + n - 2*k - 2))
    return arb(numerator) / (factorial(k) * factorial(m - k) * factorial(n - k))


def prepare():
    # Each subprocess constructs its own balls at the specified precision.
    global xs, ys, terms
    ctx.prec = 176
    xs = list(nodes(2, ODD))
    ys = list(nodes(4, EVEN))
    terms = [(m, n, [(m-k, n-k, k, coefficient(m, n, k))
                     for k in range(min(m, n) + 1)]) for m in ODD for n in EVEN]


def row(h):
    x, wx = xs[h]
    ax = [1 + i*x for i in range(128)]
    total = arb(0)
    for y, wy in ys:
        ay = [1 + j*y for j in range(33)]
        q = 1 + x*y
        u, v = (1 - x)/q, (1 + y)/q
        powers = [(1/q.sqrt())**(3*k) for k in range(33)]
        hs = [k*k*u*v for k in range(33)]
        for m, n, values in terms:
            inner = arb(0)
            for i, j, k, c in values:
                K = i*j + k*(i*u + j*v)
                D = ax[i]*ay[j] + k*(x*v*ay[j] + y*u*ax[i])
                inv = 1 / D
                inner += c * powers[k] * inv**2 * inv.sqrt() * (3*K + 5*hs[k]*inv)
            total += wx[m] * wy[n] * inner
    # arb objects need not be pickleable. str exports an enclosing ball.
    return total.str(50)


def main():
    ctx.prec = 176
    workers = int(os.environ.get("AB_WORKERS", 1))
    with ProcessPoolExecutor(max_workers=workers, initializer=prepare) as pool:
        result = sum(map(arb, pool.map(row, range(ORDER)))) * 3 / 4
    if not result.is_finite():
        raise ArithmeticError("Non-finite quadrature sum")
    print(result.str(45))


if __name__ == "__main__":
    main()
