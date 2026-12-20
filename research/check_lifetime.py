"""Finite exact checks for Contact-Lifetimes.tex.

All comparisons below use rational arithmetic. Geometry includes clusters
at widely separated distances. Nothing here simulates the fields or
proves the probabilistic, PDE or geometric measure theory arguments.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm, prod

if not __debug__:
    raise SystemExit("Run this script with assertions enabled.")


def profile():
    # At v = b * 5^(1/4) the values and v times the derivatives agree.
    assert 2**4*5 < 3**4
    c = F(2**5-1, 5)
    assert c == F(31, 5)
    for i in range(101):
        b = 1+F(i, 100)
        v4 = 5*b**4
        assert F(4, 5) == 1-b**4/v4 == 4*b**4/v4
    # Use distances 1/z^2 so that all powers remain rational.
    cases = 0
    for m in range(1, 6):
        for z in product((1, 2, 4, 7, 23), repeat=m):
            if max(z) < 4:
                continue
            H = F(sum(z))
            delta = F(1, max(z)**2)
            minus_lap = F(sum(t**5 for t in z), 4)
            assert c*delta**2/m**4 <= c/H**4 <= c*delta**2
            assert 4*c*minus_lap/H**5 >= c/m**5
            # Uniform bounds for both pieces of the second derivative.
            assert F(sum(t**3 for t in z), 2)**2/H**6 <= F(m*m, 4)
            assert 4*minus_lap/H**5 <= m
            cases += 1
    print("PASS profile joins, 31/5 and", cases, "multi-pole curvature tests")


def insertion(points):
    return [min([F(1)]+[abs(x-y) for y in points[:i]])
            for i, x in enumerate(points)]


def farthest(points):
    remaining = list(points)
    result = [remaining.pop(0)]
    while remaining:
        x = max(remaining, key=lambda x: min(F(1), *(abs(x-y) for y in result)))
        result.append(x)
        remaining.remove(x)
    return result


def dyadic(s):
    D = F(1)
    while D >= 2*s:
        D /= 2
    assert D/2 < s <= D
    return D


def forest(points, L):
    # Choose a very small scale ratio to exercise genuine nesting.
    m = len(points)
    c = F(31, 5)
    cl = min(c/m**4, c/(3**4*(2*L)**2))
    tau = F(1, 1024*L*m*m)
    assert c*tau*tau <= cl and F(1, 128)+2*L*tau < F(1, 16)
    radii, clusters = [], []
    for i, s in enumerate(insertion(points)):
        r = dyadic(s)/(64*L)
        if i:
            r = min(r, tau*radii[-1])
        distances = [abs(x-points[i]) for x in points]
        for _ in range(m):
            if all(d < r/256 or d > 16*L*r for d in distances):
                break
            r /= 8192*L
        else:
            raise AssertionError("No admissible radius")
        radii.append(r)
        cluster = {j for j, d in enumerate(distances) if d <= r/128}
        assert i in cluster and min(cluster) == i
        for j in range(i):
            distance = abs(points[j]-points[i])
            if i in clusters[j]:
                assert cluster < clusters[j]
                assert distance+2*L*r < radii[j]/16
            else:
                assert cluster.isdisjoint(clusters[j])
                assert distance > 2*L*(r+radii[j])
        clusters.append(cluster)
    return radii, clusters


def geometry():
    orders = suffixes = nested = 0
    p = F(1, 2**20)
    for P in ([0, 3, 5, 7], [0, p, p+p**3, p**5, 1, 1+p**3],
              [0, p, p**4, p**11, p**30], [0, p, p**2, 8*p, p**5]):
        points = farthest(list(map(F, P)))
        s = insertion(points)
        m = len(P)
        assert s == sorted(s, reverse=True)
        for permutation in permutations(points):
            e = sorted(insertion(permutation), reverse=True)
            assert all(b/m <= a <= 2*b for a, b in zip(e, s))
            orders += 1
        for L in (2, 23):
            _, clusters = forest(points, L)
            nested = max(nested, max(sum(i in c for c in clusters)
                                     for i in range(m)))
            for left in range(m):
                ancestors = [[j for j in range(left, k+1) if k in clusters[j]]
                             for k in range(left, m)]
                roots = {chain[0] for chain in ancestors}
                for a in product((-2, -1, 0, 1, 2), repeat=m-left):
                    b = [sum(a[j-left] for j in chain) for chain in ancestors]
                    assert 2*max(map(abs, b)) >= max(map(abs, a))
                    if max(b) < -min(b):
                        a, b = [-u for u in a], [-u for u in b]
                    # Double the residual coefficients to avoid fractions.
                    B = max(b)
                    rem = [2*u-B*(j in roots) for j, u in enumerate(a, left)]
                    rb = [sum(rem[j-left] for j in chain) for chain in ancestors]
                    assert max([0]+rb) == B and rb == [2*t-B for t in b]
                    for chain in ancestors:
                        # Monotone values v_j=(n-j)/n, v_n=0.
                        n = len(chain)
                        value = sum((n-k)*rem[j-left]
                                    for k, j in enumerate(chain))
                        assert value == sum(rb[j-left] for j in chain)
                        assert value <= n*B
                    suffixes += 1
    assert nested >= 3
    print("PASS", orders, "orders,", suffixes,
          "signed suffixes, maximum depth", nested)


def moment_factors():
    # h_i^2 = u_i. Compare before raising each factor to alpha.
    def lam(points, u):
        return prod(v/max(v, s) for v, s in zip(u, insertion(points)))

    cases = 0
    for R in [F(1, 64), F(1, 128), F(1, 256)]:
        for spacing in [8*R, 16*R, 32*R]:
            P = [F(0), spacing, R/64, spacing+R/32]
            for heights in product([R/128, R/2, R, 3*R, spacing, F(1), F(2)],
                                   repeat=4):
                u = sorted(heights)
                if u[0] > spacing:
                    continue
                new = R
                for j in [0, 1]:
                    new *= lam([p/R for p in P[j::2]], [v/R for v in u[j::2]])
                ratio = new/lam(P, u)
                assert R/spacing <= ratio <= spacing/R
                cases += 1
    print("PASS", cases, "mixed-height product factors, including ignored tests")


def scales():
    count = 0
    for h in [F(1, 2), F(3, 8), F(1, 4)]:
        for d in [F(1, 8), F(1, 4), F(3, 8), F(1, 2), F(3, 4), F(5, 4)]:
            b = min(1, d/h)
            G = min(d/h, d+1-h)
            assert G == d+(1-h)*b
            for xi in (h+(1-h)/8, h+(1-h)/2, F(1)):
                assert min(d/xi, d+1-xi) < G
            L = lcm(h.denominator, d.denominator)
            P, Q = int(h*L), int(d*L)
            for n in range(1, 21):
                # Geometric grid u_j=2^(-Lj), eps=2^(-Pn).
                eps = F(2)**(-P*n)
                terms = [F(2)**(-Q*j)*min(1, eps*2**(P*j))
                         for j in range(2*n+1)]
                assert terms[n] == F(2)**(-Q*n)
                factor = n+1 if P == Q else 1
                main = F(2)**(-min(P, Q)*n)*factor
                assert main <= sum(terms) <= 4*main
                count += 1
            for e in (F(1, 100), F(1, 17)):
                gamma = b-e
                m = 1+int(b/e)
                assert (m-1)*b-m*gamma > 0
    print("PASS", count, "scale sums and the release and graph exponents")


def attenuation():
    count = 0
    for lam in [F(1, 10**6), F(1, 8), F(1), F(7), F(70), F(10**6)]:
        z = lam/(7+lam)
        theta = 1-F(3, 4)*z
        assert 0 < theta < 1
        for q, s in product(range(33), repeat=2):
            f = 1-F(q, 32)
            g = F(s, 32)
            B = 1-z*f*g
            assert B >= 1-z and -z*(f+6*g)+lam*B >= 0
            if not f or not g:
                assert B == 1
            if q <= 8 and s == 32:
                assert B <= theta
            count += 1
    print("PASS", count, "parabolic barrier and contraction tests")



def packing():
    cases = 0
    for t, eps in product([F(1, 9), F(1), F(7, 3)], [F(1, 2), F(1, 7), F(1, 32)]):
        lengths = []
        tau = t/2
        while tau <= t:
            end = tau+eps*tau/t
            assert end <= t+eps and t/2 <= tau <= t
            if lengths:
                assert lengths[-1][1] < tau
            lengths.append((tau, end))
            tau += 2*eps
        assert t/(4*eps) <= len(lengths) <= 1+t/(4*eps)
        weights = [right-left for left, right in lengths]
        for m in range(2, 15):
            k = 2*m-1
            assert 2*m == 1+k and k-1 == 2*(m-1)
            lhs = sum(w**m for w in weights)**2
            assert lhs <= sum(w**k for w in weights)*sum(weights)
            for kap in [F(1, 4), F(1, 7), F(1, 100000)]:
                gain = min(kap, F(1, 2*m))
                assert gain*(m-F(1, 2)) < F(1, 2)
                assert m != 2 or gain == kap
                cases += 1
    print("PASS", cases, "packing, Cauchy and localization tail tests")


if __name__ == "__main__":
    profile()
    geometry()
    moment_factors()
    scales()
    attenuation()
    packing()
