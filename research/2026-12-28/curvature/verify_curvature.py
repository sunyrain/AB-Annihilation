"""Finite certificates for Local Curvature of Two-Species Annihilation.

Python 3.10+ and python-flint 0.9.0. No input files. Run without -O.
All inequalities in this file are comparisons of disjoint real balls.
The code covers finite arithmetic, not the continuum or regularity proofs.

Jiangjie Qiu, 28 December 2026, CC BY 4.0. Adapted from the common
Fourier-Hermite projection in J. Qiu's 28 December 2026 projection
addendum, including its quadrature map, transfer recurrence and basis.
OpenAI Codex assisted with derivation, coding and verification.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import comb

import flint
from flint import acb, arb as R, arb_mat as Mat, ctx

if not __debug__:
    raise RuntimeError("Please run without -O, -OO or PYTHONOPTIMIZE.")

ctx.prec = 224
ctx.threads = 1
N, K, D = 384, 6, 6
L = 384
ZERO, ONE = R(0), R(1)
PI = R.pi()
MU = (2 / PI).sqrt()
RHO = R(6) / 5
EPS = R(10) ** -45


def show(label, *args):
    print(label, *(x.str(15) if isinstance(x, R) else x for x in args),
          flush=True)


@lru_cache(None)
def b(j):
    assert j >= 0
    return R(comb(2 * j, j)) / 4 ** j


@lru_cache(None)
def coeff(n):
    if n == 0:
        return ZERO  # T kills the constant part of the absolute value.
    j = (n - 1) // 2
    den = (2 * j + 1) * (1 if n % 2 else n)
    return (-1) ** j * MU * (b(j) / den).sqrt()


@lru_cache(None)
def hermite_zero(n):
    assert n >= 0
    return ZERO if n % 2 else (-1) ** (n // 2) * b(n // 2).sqrt()


@lru_cache(None)
def sign_entry(n, m):
    if n % 2 == m % 2:
        return ZERO
    o, e = (n, m) if n % 2 else (m, n)
    return MU * R(o).sqrt() * hermite_zero(o - 1) * hermite_zero(e) / (o - e)


@lru_cache(None)
def rising(n, j):
    """(n/2)_j / j!"""
    if j == 0:
        return ONE
    return rising(n, j - 1) * (n + 2 * j - 2) / (2 * j)


def check_ellipse():
    """Bound all quadrature integrands on one complex ellipse."""
    parts = 32768
    for i in range(parts):
        angle = PI * R(2 * i + 1, 1) / (2 * parts)
        sn, cs = angle.sin_cos()
        x = acb(2 + (RHO + 1/RHO) * cs, (RHO - 1/RHO) * sn) / 4
        v = 1 - (1 - x**4)**4
        assert v.real > R("-.0006") and abs(v) < R("1.02")
        assert abs(1 - v*v) < R("1.004")
        assert abs(16 * x**3 * (1 - x**4)**3) < 160
    # Schwarz reflection and the maximum principle fill the whole ellipse.
    floor = 1 - N * R(".0006")
    assert floor > R(".69" if N == 512 else ".76")
    assert R("2.02") / floor < 3
    assert R("2.02") / R(".9994") < 3
    # pi(v) v'(x) uniformly in the dimension, both parities and all rows.
    base = (160 * R(3) * N / 2 * R("1.004") ** (3 * N // 4)
            * 2 / floor**R("2.5"))
    assert base < R(10)**7
    # R_n has modulus <100 for |a|<3 and Re a>0.
    assert 1 + (3 + 4*9 + 8*27) / R(3) < 100
    assert 1 + 3 * (1 + 2*R(3).sqrt()) < 100
    bound = R(10)**11
    assert base * 3**D < bound and base * 100 < bound
    err = 4 * bound * RHO**(-2 * L) / (1 - 1/RHO)
    assert err < EPS
    show("ellipse error bound", err, "added radius", EPS)


@lru_cache(None)
def nodes():
    result = []
    for j in range(L):
        z, w = R.legendre_p_root(L, j, weight=True)
        x = (1 + z) / 2
        v = 1 - (1 - x**4)**4
        assert 0 < v < 1
        jac = 16 * x**3 * (1 - x**4)**3
        step = (1 - x**4) * (1 + v).sqrt().sqrt()
        result.append((v, step, w * jac / 2))
    return tuple(result)


def ratio(d, odd, den, n, v):
    a = den / (n + 1) if odd else den / (n * (1 + v))
    if d == 1:
        return 1 - a if odd else 1 - a / (1 + a.sqrt())**2
    if d == 2:
        return 1 - a*a if odd else ONE
    if odd:
        return 1 + a * (1 + 4*a - 8*a*a) / 3
    return 1 + a * (1 + 2*a.sqrt()) / (3 * (1 + a.sqrt())**2)


def moments(d, n):
    """M[i][j] integrates pi(v) lambda(v)^i v^j, and J the second moment."""
    eps = (-1)**n
    mm = [[ZERO] * (D + 1) for _ in range(D + 1)]
    jn = ZERO
    for v, step, wt in nodes():
        den = 1 + n*v
        t = wt * (d*n) / 2 * step**(d * (n - 1))
        if d == 1:
            t /= (1 + v).sqrt() * den * den.sqrt()
        elif d == 2:
            t /= den * den
        else:
            t *= (1 + v).sqrt() / (den * den * den.sqrt())
        lam = (1 + eps*v) / den
        jn += t * ratio(d, n % 2, den, n, v)
        mm[0][0] += t
        left = right = t
        for j in range(1, D + 1):
            left *= lam
            right *= v
            mm[j][0] += left
            mm[0][j] += right
    error = R(0, EPS)
    jn += error
    mm[0][0] += error
    for j in range(1, D + 1):
        mm[j][0] += error
        mm[0][j] += error
    for i in range(1, D + 1):
        for j in range(1, D + 1):
            mm[i][j] = (mm[i-1][j-1] + eps*mm[i-1][j] - mm[i][j-1]) / n
    assert 0 < mm[0][0]
    if d == 2 and n == 1:
        # Directly I_1=1/2 and J_1=1/4, so this row is entirely scalar.
        assert jn.contains(R(1)/4)
    else:
        assert mm[0][0]**2 < jn
    if n == 1:
        assert mm[0][0].contains(R(d) / 4)
    if d == 2 and n % 2 == 0:
        assert jn.overlaps(mm[0][0])
    return mm[0][0], jn, mm


def radial_row(d, n, ell, mm):
    """All channels K of a single row. The Fourier order is twice m."""
    eps = (-1)**n
    result = []
    for m in range(1, D + 1):
        values = [eps**m * (-eps*ell)**i *
                  (mm[i][m] - 2*i*mm[i][m-1]/(d*n))
                  for i in range(m+1)]
        for j in range(m+1):
            if ell > 1 or j == m:
                norm = (rising(d, j) * rising(d*(ell-1), m-j)).sqrt()
                result.append(norm * values[0])
            values = [a+c for a, c in zip(values, values[1:])]
    return result


def inner(a, c):
    assert a.nrows() == c.nrows() and a.ncols() == c.ncols()
    return sum((x*y for x, y in zip(a.entries(), c.entries())), ZERO)


def row_energy(a):
    return [sum((a[i, j]**2 for j in range(a.ncols())), ZERO)
            for i in range(a.nrows())]


def finite_projection(d, rows):
    """Factor each signed Gram sum before taking Hilbert space products."""
    energy = [ZERO] * (N + 1)
    cross = sy = sp = trace = ZERO
    for k in range(K + 1):
        odd = [i for i in range(1, N+1, 2) if i >= k]
        even = [i for i in range(0, N+1, 2) if i >= k]
        # m=0 belongs in the range when projecting S P, even though y_0=0.
        s = Mat([[sign_entry(n-k, m-k) for m in even] for n in odd])
        st = s.transpose()
        h = Mat([[hermite_zero(m-k) for m in even]])
        for ell in (range(1, k+1) if k else [0]):
            mult = (-1)**(k-ell) * comb(k, ell)

            def vector(n):
                if k == 0:
                    return [coeff(n) * (n % 2 - rows[n][0])]
                scale = coeff(n) * R(comb(n, k)).sqrt()
                return [scale * x for x in rows[n][2][ell]]

            p = Mat([vector(n) for n in odd])
            y = Mat([vector(m) for m in even])
            sy0, sp0 = s*y, st*p
            cross += mult * inner(p, sy0)
            assert inner(p, sy0).overlaps(inner(sp0, y))
            sy += mult * inner(sy0, sy0)
            sp += mult * inner(sp0, sp0)
            for indices, mat in [(odd, p), (even, y)]:
                for n, z in zip(indices, row_energy(mat)):
                    energy[n] += mult*z
            if k > 0 and k % 2 == 0:
                tr = h*y
                trace += mult * inner(tr, tr)
        if k == 0:
            scalar_defect = sum(energy[2::2], ZERO) - sy
    assert 0 < scalar_defect and 0 < trace
    return energy, cross, sy, sp, trace, scalar_defect


def tails(d):
    """Scalar and nonscalar tails above the last even order N."""
    sqrt_n = R(N).sqrt()
    fourth_n = sqrt_n.sqrt()
    if d == 1:
        # k=(n-1)/4. Use k<=n/4 and k-1>=(n/4)(1-5/N).
        cap = (PI.sqrt() / 2).sqrt() / (1 - R(5)/N).sqrt().sqrt() + 1/fourth_n
        assert cap < R("1.2")
        epsilon, extra = R("1.2") / fourth_n, ZERO
        delta = R(1) / 4
    elif d == 2:
        assert (PI / (2*(1-R(3)/N))).sqrt() < R("1.5")
        epsilon, extra = R("1.5") / sqrt_n, ZERO
        delta = epsilon
    else:
        assert (PI / (9*(1-R(4)/(3*N)))).sqrt() < R(".6")
        assert (ONE / (12*(N - 1))).exp() < R(4)/3
        epsilon, extra = R(".6") / sqrt_n, R(2)/N
        delta = epsilon + extra
    odd_tail = 1 - sum((coeff(n)**2 for n in range(1, N+1, 2)), ZERO)
    even_tail = 1 - MU**2 - sum((coeff(n)**2 for n in range(2, N+1, 2)), ZERO)
    assert odd_tail > 0 and even_tail > 0
    p_tail = odd_tail * (epsilon + extra)
    y_tail = even_tail * (ONE if d < 3 else R(9)/8)
    trace_tail = (delta * odd_tail * (PI / (2*N)).sqrt()).sqrt()
    return epsilon, p_tail, y_tail, trace_tail


def verify(d):
    show("dimension", d)
    rows = {0: (ZERO, ZERO, {})}
    for n in range(1, N+1):
        i, j, mm = moments(d, n)
        vectors = {ell: radial_row(d, n, ell, mm)
                   for ell in range(1, min(n, K)+1)}
        rows[n] = (i, j, vectors)
    show("I_1, J_1, I_2, J_2", *rows[1][:2], *rows[2][:2])
    energy, cross, sy, sp, trace, scalar = finite_projection(d, rows)
    eps, pt, yt, tt = tails(d)
    omitted = [ZERO]
    for n in range(1, N+1):
        i, j, _ = rows[n]
        e = coeff(n)**2 * (j + (n % 2)*(1 - 2*i)) - energy[n]
        if d == 2 and n == 1:
            assert e.contains(0)
            e = ZERO
        else:
            assert 0 < e
        omitted.append(e)

    m0 = MU * sum((rows[n][0]*b(n//2 - 1)/n for n in range(2, N+1, 2)), ZERO)
    ml = m0 + MU*b(N//2)*(1 - eps)
    mh = m0 + MU*b(N//2)*(ONE if d < 3 else 1 + ONE/N)
    wi = sum((n * omitted[n] for n in range(2, N+1, 2)), ZERO)
    assert trace.sqrt() > tt and ml > 0
    al = (ml**2 + (trace.sqrt() - tt)**2) / 2
    ah = (mh**2 + ((trace + wi).sqrt() + tt)**2) / 2

    ep = sum(omitted[1::2], ZERO) + pt
    ey = sum(omitted[2::2], ZERO) + yt
    lp = sum(energy[1::2], ZERO) - sp
    ly = sum(energy[2::2], ZERO) - sy
    assert lp > 0 and ly > scalar
    err_both = (ep * ey).sqrt() / MU
    err_y = (yt * lp).sqrt() / MU
    err_p = (pt * ly).sqrt() / MU
    err_p_lower = (pt * (ly - scalar if d < 3 else ly)).sqrt() / MU
    bl = cross/MU - err_both - err_y - err_p_lower
    bh = cross/MU + err_both + err_y + err_p
    lower, upper = al + bl, ah + bh
    median = {1: (".36177", ".37059"), 2: (".54761", ".55011"),
              3: (".66804", ".66913")}[d]
    assert ml > R(median[0]) and mh < R(median[1])
    show("slice mean lo hi", ml, mh)
    show("trace retained finite omitted cap and tail norm", trace, wi, tt)
    show("mixed finite and errors (both, Y, P lo, P hi)",
         cross/MU, err_both, err_y, err_p_lower, err_p)
    fine_intervals = {
        1: (".08698", ".10412", "-.05457", "-.03581", ".03242", ".06830"),
        2: (".17059", ".17992", "-.06967", "-.05434", ".10093", ".12558"),
        3: (".24164", ".24805", "-.07806", "-.04797", ".16359", ".20008"),
    }[d]
    for i, (x, y) in enumerate([(al, ah), (bl, bh), (lower, upper)]):
        assert x > R(fine_intervals[2*i]) and y < R(fine_intervals[2*i+1])
    show("A lo hi and B lo hi", al, ah, bl, bh)
    show("kappa lo hi", lower, upper)
    target = {1: ("0.032", "0.069"), 2: ("0.100", "0.126"),
              3: ("0.163", "0.201")}[d]
    lo, hi = map(R, target)
    assert lower > lo and upper < hi
    h = R(d*(d+2)) / 96
    no_trace = ml**2/2 + bl
    no_scalar = al + cross/MU - err_both - err_y - err_p
    show("diagnostic: low score without perpendicular trace, without sign",
         no_trace, no_scalar)
    if N == 384:
        assert no_trace < h
        if d == 1:
            assert no_scalar < R(".02925") < h
    modulus = R({1: ".0015", 2: ".033", 3: ".0135"}[d])
    assert 2*(lower - h) > modulus
    show("one-step coefficient and excess modulus", h, modulus)
    show("PASS", target[0], "< kappa <", target[1])
    return lo, hi


def main():
    global N, L
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--dimension", type=int, choices=(1, 2, 3))
    parser.add_argument("--refine", action="store_true")
    args = parser.parse_args()
    if args.refine:
        N, L = 512, 448
    show("python-flint", flint.__version__, "bits", ctx.prec, "N K D L", N, K, D, L)
    check_ellipse()
    if args.dimension:
        verify(args.dimension)
    else:
        x, y, z = [verify(d) for d in (1, 2, 3)]
        assert 0 < x[0] and x[1] < y[0] and y[1] < z[0]
        show("PASS ordered intervals in all three dimensions")


if __name__ == "__main__":
    main()
