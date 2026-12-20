"""Exact algebra and finite comparisons for Deterministic-Entrance.tex.

No test implements a limiting Gaussian field or a particle scaling limit.
Run with the packages in the repository's verification environment.
"""

from fractions import Fraction as F
from itertools import product
from math import prod

import sympy as S

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def identities():
    t, s, r, l = S.symbols("t s r l", positive=True)
    z, h, a, d, e, p, u, v = S.symbols("z h a d e p u v")
    # Heat potential and Cameron--Martin ratio.
    kernel = S.exp(-r**2/(4*t))/(4*S.pi*t)**2
    newton = S.exp(-r**2/(4*t))/(4*S.pi**2*r**2)
    assert S.simplify(S.diff(newton, t)-kernel) == 0
    assert S.expand(-((z+a+h)**2-(z+h)**2)/2 + z*a+a*h+a*a/2) == 0
    # Coarse factor extraction and two residual factors in the tilted law.
    cost = p*h*(d+e)+(d+e)**2/2-((h+d)**2+(h+e)**2-2*h**2)/2
    assert S.expand(cost - d*e - (p-1)*h*(d+e)) == 0
    # Time evolution of U applied to two inputs differing by a fixed shift.
    phi, ms, i, ip, ns, nt = S.symbols("phi ms i ip ns nt")
    w = u + i-ms-phi
    wp = v + ip-ms-phi-nt+ns
    assert S.expand(wp-w+nt-ip-(v-u+ns-i)) == 0
    assert S.expand(l+w-u-i-((1+h/2)*l-ms-h*l/2-phi)) == 0
    # Charge and heat equations after removing the deterministic factor.
    m, mu, b = S.symbols("m mu b")
    assert S.expand(a-mu-z-(m-mu)-(a-m-z)) == 0
    assert S.expand(b-mu-(m-mu)-(b-m)) == 0
    assert S.expand((z-h+p)**2-((z-h)**2+p*p+2*p*(z-h))) == 0
    # For compact Gaussian probes of common variance v and covariance d.
    assert S.simplify((S.exp(-v+d) - S.exp(-v-d))/2
                      - S.exp(-v)*S.sinh(d).rewrite(S.exp)) == 0
    print("PASS heat, translation, tilt, survival, charge, centering and covariance")


def association():
    # All upward sets on the Boolean cube of dimension three, with independent
    # but generally different Bernoulli probabilities. Use a base mass 1 in the
    # likelihood, so the normalized tilted measure is always defined.
    points = list(product(range(2), repeat=3))
    pairs = [(i, j) for i, x in enumerate(points) for j, y in enumerate(points)
             if all(a <= b for a, b in zip(x, y))]
    masks = [w for w in product(range(2), repeat=len(points))
             if all(w[i] <= w[j] for i, j in pairs)]
    assert len(masks) == 20
    cases = 0
    for odds in product((1, 2, 5), repeat=3):
        weights = [prod(o if t else 1 for o, t in zip(odds, x))
                   for x in points]
        base = sum(weights)
        for rank in masks:
            tilted = [w*(1+7*b) for w, b in zip(weights, rank)]
            for upper in masks:
                def dec(u):
                    return sum(w*(1-b) for w, b in zip(u, upper))
                assert base*dec(tilted) <= sum(tilted)*dec(weights)
                cases += 1
    assert cases == 10800
    print("PASS", cases, "ordered likelihood and decreasing-test comparisons")


def margins():
    # Test parameters very close to the open boundary without rounding.
    cases = 0
    for k in [F(2*i, 4096) for i in range(4096)] + [
            2-F(1, 2**i) for i in range(1, 129)]:
        q = F(4) + 4/(2-k)
        p, big = q/(q-1), q*q
        alpha = (1/q-1/big)/(1-1/big)
        assert alpha == 1/(q+1)
        assert 1 < p < 2 and 2*k < 4
        assert alpha > k*(p-1)/2
        assert (alpha-k*(p-1)/2)*(2*(q*q-1)) == (2-k)*q-(2+k)
        cases += 1
    for q in range(3, 64):
        assert F(1, q+1) < F(1, q-1)
    print("PASS", cases, "strict heat margins and 61 failed margins at equality")


def sampling():
    # Covariance kernel of W tested on a centered unit cube under successive
    # factors 2 in time. The spatial dimension four gives 2^(-|i-j|).
    cases = 0
    for coeff in product(range(3), repeat=6):
        total = sum(coeff)
        if not total:
            continue
        # Multiply by 32 to clear the denominator.
        variance = sum(w*u*(32 >> abs(i-j)) for i, w in enumerate(coeff)
                       for j, u in enumerate(coeff))
        for radius in range(3):
            biggest = max(sum(coeff[j:j+2*radius+1]) for j in range(6))
            assert variance >= biggest**2*(32 >> (2*radius))
            assert variance <= 32*biggest*total + (32 >> (radius+1))*total**2
            cases += 1
    assert cases == 2184
    print("PASS", cases, "weighted covariance and concentration bounds")


if __name__ == "__main__":
    identities()
    association()
    margins()
    sampling()
