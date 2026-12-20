"""Finite checks for Critical-Threshold.tex.

Exact product-law and geometry computations are separated from formal
differentiation on the logarithmic cylinder. These tests do not replace
the limits, Gaussian estimates, comparison arguments or random tree.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from sympy import Function, Rational, diff, exp, factor, simplify, symbols


def association():
    # Three nested tests reuse the same five independent Bernoulli inputs.
    # Work with the original law, never a projection or its conditional law.
    d = 5
    rows = list(product(range(2), repeat=d))
    odds = [F(i+2, i+4) for i in range(d)]
    weights = [prod(p if bit else 1-p for bit, p in zip(row, odds))
               for row in rows]
    assert sum(weights) == 1
    all_rows = (1 << len(rows))-1

    def mass(mask):
        return sum(w for i, w in enumerate(weights) if mask >> i & 1)

    def event(coeff, bound):
        return sum(1 << i for i, row in enumerate(rows)
                   if sum(a*b for a, b in zip(coeff, row)) <= bound)

    library = [event(coeff, bound) for coeff in (
        (1, 2, 3, 4, 5), (3, 0, 1, 4, 0), (4, 3, 2, 0, 0), (2, 0, 0, 0, 3)
    ) for bound in (0, 2, 4, 5)]
    tested = strict = 0
    for a, b, c in combinations(library, 3):
        joint, bound = mass(a & b & c), mass(a & b)*mass(c)
        assert joint >= bound >= mass(a)*mass(b)*mass(c)
        strict += joint > bound
        tested += 1
    assert strict > 0
    # The two centered residual coordinates from (1,-1) have negative
    # covariance. Treating their decreasing signs as associated fails.
    left = sum(1 << i for i, row in enumerate(rows) if row[0] < row[1])
    right = sum(1 << i for i, row in enumerate(rows) if row[1] < row[0])
    assert mass(left & right) < mass(left)*mass(right)
    print("PASS", tested, "nested product tests,", strict,
          "strict, opposite signs after projection")

    # Repeat the same marginal family with overlapping events at every depth.
    # Compute the full joint paths and the products of their marginal masses.
    family = [library[i] for i in (7, 11, 14)]
    beta, root = mass(library[3]), library[3]
    M = sum(mass(g) for g in family)
    assert M > 1
    paths = 0
    for k in range(1, 7):
        total = 0
        for path in product(family, repeat=k):
            joint = root & all_rows
            for g in path:
                joint &= g
            assert mass(joint) >= beta*prod(mass(g) for g in path)
            total += mass(joint)
            paths += 1
        assert total >= beta*M**k
        assert total/len(family)**k >= beta*(M*F(1, 4)**3)**k
    print("PASS", paths, "dependent paths with a single root factor")


def pressure_and_boxes():
    # Logarithms to base 2 are rational in this model. q is read from
    # low heights 2^(-N/2), n is the common selected depth.
    ncase = 0
    for N in (256, 1024, 4096):
        for e in [F(1, 32), F(1, 16)]:
            for j in range(int(e*N), int(2*e*N)+1, 2):
                m = N-j
                for n in (m, -int(-m*(1-e)) + 1):
                    assert n >= (1-3*e)*N and (1-e)*m <= n <= m
                    for q in (F(31, 10), F(9, 2), F(6), F(19, 2)):
                        k = 3*n-N*q/2
                        assert k/n >= 3-q/(2*(1-3*e))
                        assert 6-2*k/n == N*q/n
                        assert (6-2*k/n >= 6) == (k <= 0)
                        ncase += 1
    print("PASS", ncase, "logarithmic scale and endpoint inequalities")

    # Count disjoint neighboring intervals and the retained good levels.
    total = 0
    for N in range(128, 401):
        left = (N+3)//4
        assert F(N-left+1, 2)-4 >= F(N, 3)
        last_lo = 2
        for n in range(left, N-3):
            r = F(1, 2**n)
            lo, hi = F(7, 8)*r, F(9, 8)*r
            assert F(1, 2**(N+1)) < lo < hi < last_lo
            assert hi + F(1, 2**(N+1)) < 4*r
            assert r*F(1, 4) == r*F(1, 2)**2
            last_lo = lo
            total += 1
    print("PASS", total, "disjoint neighbor and square-root height tests")


def local_algebra():
    cases = 0
    for n in range(1, 125):
        alpha = F(1, n)
        d = F(n+1, n+2)
        p = 1+alpha
        dual = p/alpha
        assert 1/p+1/dual == 1
        # Gaussian exponent after Holder and raising to power p.
        exponent = p*(dual*dual-dual)*d*d/(2*dual)
        assert exponent == (1+1/alpha)*d*d/2
        for x in range(-7, 8):
            assert (x*x-(x+d)**2)/2 == -x*d-d*d/2
            for a in (F(1, 20), F(5, 3), F(29, 2)):
                B, V = F(n+7, n), F(7, n)
                H = V-x
                g = max(H+min(x, -a)-1, 0)
                assert 0 <= g <= V <= g+1+max(x, -a)-min(x, -a)
                # Check a strictly feasible supersolution with constant forcing.
                r, K = F(1, 16), 4*B
                b = K/16
                L = 96*K+a/b**3
                level = b+K*r*r
                assert -96*K >= -L+a/level**3
                assert level < K/8
                cases += 1
    print("PASS", cases, "Gaussian costs, height and supersolution bounds")

    count = 0
    for b1, b2, u1, u2, t in product(range(1, 6), repeat=5):
        if b2 <= b1:
            continue
        l = F(t, 6)
        power = ((1-l)*b1+l*b2)**4/((1-l)*u1+l*u2)**3
        assert power <= (1-l)*F(b1**4, u1**3)+l*F(b2**4, u2**3)
        q1, q2 = 3+u1*b1+u2*b1*b1, 3+u1*b2+u2*b2*b2
        assert q2-q1 >= (F(b2, b1)-1)*(q1-3) > 0
        count += 1
    print("PASS", count, "perspective and strict secant checks")


def cylinder():
    # Independent symbolic differentiation of the radial Laplacian and
    # the two Green kernel pieces, including the distributional jump.
    t, z, beta, nu, C = symbols("t z beta nu C", positive=True)
    v = Function("v")(t)
    u = exp(t/2)*v
    lap = exp(-2*t)*(diff(u, t, 2)+diff(u, t))
    assert simplify(exp(3*t/2)*lap -
                    (diff(v, t, 2)+2*diff(v, t)+Rational(3, 4)*v)) == 0
    left = exp((nu-1)*t)/(2*nu)
    right = exp(-(nu+1)*t)/(2*nu)
    assert left.subs(t, 0) == right.subs(t, 0)
    assert simplify(diff(right-left, t).subs(t, 0)) == -1
    for piece in (left, right):
        assert simplify(-diff(piece, t, 2)-2*diff(piece, t)+(nu**2-1)*piece) == 0
    # Integrals of G^2 and |G'|^2 on the two half-lines.
    h = 1/(8*nu**2)
    assert simplify(h*(1/(nu-1)+1/(nu+1))-1/(4*nu*(nu**2-1))) == 0
    assert simplify(h*((nu-1)+(nu+1))-1/(4*nu)) == 0
    rem = 3*z/4+beta**4/(4*z**3)-beta
    assert factor(4*z**3*rem-(z-beta)**2*(3*z**2+2*beta*z+beta**2)) == 0
    assert rem.subs(z, beta) == diff(rem, z).subs(z, beta) == 0
    assert simplify(diff(rem, z, 2).subs(z, beta)-3/beta) == 0
    assert simplify((beta+C/beta)**2-beta**2-2*C-C**2/beta**2) == 0
    print("PASS radial Laplacian, Green jump, two kernel norms and cubic cancellation")

    cases = 0
    for i in range(1, 80):
        for j in range(1, 80):
            b, y = F(i, 9), F(j, 10)
            error = 3*y/4+b**4/(4*y**3)-b
            assert error >= 3*(y-b)**2/(4*y)
            if y <= 2*b:
                assert (y-b)**2 <= F(8, 3)*b*error
            else:
                assert y-b <= F(8, 3)*error
            if abs(y-b) <= b/2:
                assert error <= 6*(y-b)**2/b
            # A shifted normal evaluated in the reverse direction.
            x = b-y
            assert ((x+b)**2-x**2)/2 == b*x+b*b/2
            cases += 1
    print("PASS", cases, "cylinder remainder bounds and reverse Gaussian tilts")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    association()
    pressure_and_boxes()
    local_algebra()
    cylinder()
