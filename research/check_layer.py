"""Independent scalar checks for Layer-Cancellation.tex.

Only the radial covariance samples use interval arithmetic. The sign and
threshold tests use exact fractions, including the polynomial test density.
The estimates for Gaussian fields, the response and the limit are analytic.
"""
from fractions import Fraction as Q
from itertools import product

from flint import arb, ctx


def sign(x):
    return int(x > 0) - int(x < 0)


def layer(x, a):
    return abs(x+a) - abs(x) - sign(x)*a


def covariance():
    ctx.prec = 240
    trials = 0
    for dim, direction, j in product((3, 4), (-1, 1), range(2, 51)):
        h = arb(1)/(2**j)
        t = 1+direction*h
        z = (t-1)/(1+t)
        for radius in (0, h*h, h, 2*h, h.sqrt(), 1, 2):
            # Direct regression of the radial gradient on (X,U).
            a = (2*t.sqrt()/(1+t))**arb(dim/2) * (-radius**2/(4*(1+t))).exp()
            var = 1-a*a
            corr = -a*radius/(2*(1+t))
            radial = (1/(4*t)-corr*corr/var)/(a*a)
            s = radius**2/(2*(1+t))
            denominator = s.exp()/(1-z*z)**arb(dim/2)-1
            numerator = denominator-(1+z)*s
            assert radial > 0 and var > 0 and denominator > 0
            assert (radial*4*t*a*a).overlaps(numerator/denominator)
            assert numerator > (s*s+z*z)/4
            assert radial*4*t*a*a > h/100
            trials += 1
    print("PASS", trials, "two-sided conditional gradient samples at 240 bits")


def freeze():
    # Verify the homogeneous and additive error algebra used to freeze a layer.
    tests = 0
    grid = [Q(k, 4) for k in range(-4, 5)]
    for a, x, u, v in product((Q(1, 8), Q(1, 2), Q(1)), grid, grid, grid):
        r = Q(1, 3)
        difference = abs(layer(a*x, r*u)-layer(x, r*v))
        bound = 2*r*abs(u-a*v)+2*r*(1-a)*abs(v)
        assert layer(a*x, r*u) == a*layer(x, r*u/a)
        assert difference <= bound
        if abs(x) > max(r*abs(u)/a, r*abs(v)):
            assert difference == 0
        left, right = a*x+r*u, a*x+a*r*v
        if sign(left) != sign(right):
            assert max(abs(left), abs(right)) <= r*abs(u-a*v)
        assert sign(right) == sign(x+r*v)
        tests += 1
    print("PASS", tests, "frozen multipliers and shifted signs, including endpoints")


def inverse_length():
    # Test a Lipschitz shift built from signed absolute values of affine functions.
    # Integrate the preimage length by exact affine interpolation on every segment.
    roots = [Q(-2), Q(-1, 2), Q(2, 5), Q(1)]
    nodes = [Q(-32), *roots, Q(32)]
    trials = 0
    for weights in product((-2, 0, 3), repeat=4):
        lip = sum(map(abs, weights))
        for r in (Q(1, 100), Q(1, 8)):
            sigma = 2*r*lip + Q(1, 7)

            def value(x):
                return sigma*x + r*sum(w*abs(x-z) for w, z in zip(weights, roots))

            heights = [value(x) for x in nodes]
            for center, half in product((Q(-1), Q(0), Q(3, 5)), (Q(1, 19), Q(1, 3))):
                length = Q(0)
                for x, y, fx, fy in zip(nodes, nodes[1:], heights, heights[1:]):
                    assert fy-fx >= sigma*(y-x)/2
                    overlap = max(0, min(fy, center+half)-max(fx, center-half))
                    length += overlap*(y-x)/(fy-fx)
                assert length <= 4*half/sigma
                trials += 1
    print("PASS", trials, "exact interval preimages for piecewise affine shifts")


def moving_zero():
    # Use the even density 3/4 (1-g^2) on [-1,1]. Its polynomial integrals
    # allow an exact test of the sign formula and the reflection at order two.
    trials = 0
    for j, y, d, w in product((5, 10, 20, 30), range(-3, 4), range(-2, 3), range(-2, 3)):
        r = Q(1, 2**j)
        pair = Q(0)
        for direction in (-1, 1):
            z, v = Q(direction*d), Q(direction*w)
            q = -(r*y+r*r*v)/(1+r*z)
            assert abs(q) < 1

            def primitive(x):
                return Q(3, 4)*(y*(x-x**3/3)+z*(x*x/2-x**4/4))

            values = sorted({Q(-1), Q(0), q, Q(1)})
            integral = Q(0)
            for a, b in zip(values, values[1:]):
                g = (a+b)/2
                s = sign((1+r*z)*g+r*y+r*r*v)-sign(g)
                integral += s*(primitive(b)-primitive(a))
            assert integral == -2*primitive(q)
            residual = q*y+q*q*z/2 + r*y*y-r*r*(3*y*y*z/2-y*v)
            assert (1+r*z)**2*residual == r**3*z*(v-z*y)*(4*y+r*(v+3*z*y))/2
            pair += integral/2
            trials += 1
        assert abs(pair-Q(3, 2)*r*y*y) <= 500*r**3
    print("PASS", trials, "moving zeros with exact polynomial integration and reflection")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    covariance()
    freeze()
    inverse_length()
    moving_zero()
