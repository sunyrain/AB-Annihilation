"""Exact scalar checks for the time-split sufficient condition.

No simulation or PDE solver is involved. The covariance estimate, the
energy balance and the reaction test are external analytic assumptions.
"""
from fractions import Fraction as F
from math import factorial


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def integrate_square(poly, p):
    # Integrate (p-2x) P(x)^2 from zero to p/2, in the monomial basis.
    end = p / 2
    return sum(u * v * end ** (i + j + 1) * p / ((i + j + 1) * (i + j + 2))
               for i, u in enumerate(poly) for j, v in enumerate(poly))


def constants(n, r, ratio=F(1)):
    # p = 1 + 1/n, lambda = r^n, delta/d_s <= ratio.
    require(0 < r < 1 and n > 0 and ratio > 0, "parameter domain")
    p, cut = 1 + F(1, n), r ** n
    cost = n * (1 / r - 1)
    theta = ratio * p ** 2 * cost / 8
    require(0 < theta < 1, "late window must be absorbable")
    band = integrate_square([0, 1], p)
    require(band == p ** 4 / 96, "band coefficient")
    early = cut ** 2 * band / (16 * (1 - theta))
    return p, cut, cost, theta, early, (p - 1) / early


def main():
    p = F(4, 3)
    cubic = [F(0)] + [F((-1) ** (i+1), factorial(i)) for i in range(1, 4)]
    j = integrate_square(cubic, p)
    require(j == F(9400, 413343), "cubic integral")
    require(16 * (p - 1) / j == F(275562, 1175), "unsplit cubic threshold")
    require(16 * (p - 1) / integrate_square([0, 1], p) == 162, "linear threshold")
    print("Unsplit bounds  162 and 275562/1175")
    first = constants(3, F(1, 2))
    require(first == (p, F(1, 8), 3, F(2, 3), F(1, 10368), 3456), "first split")
    require(first[4] * 3456 == p-1, "equality is insufficient for contraction")
    p, cut, cost, theta, early, limit = constants(64, F(9, 10))
    require(cost == F(64, 9) and theta == F(4225, 4608), "second split")
    require(cut < F(1, 848), "time cutoff")
    coarse = p**4 / (1536 * 848**2 * (1 - theta))
    require(early < coarse and 1300000 * coarse < p-1, "conservative threshold")
    require(1348723 < limit < 1348724, "unrounded arithmetic")
    print("Split bounds at delta <= d_s and b = 0")
    print("p = 4/3     z < 3456")
    print("p = 65/64   z <= 1300000 (conservative)")
    print("Analytic assumptions remain to be verified for the particle limits.")


if __name__ == "__main__":
    main()
