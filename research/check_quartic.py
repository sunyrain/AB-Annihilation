"""Scalar checks of Quartic-Response.tex, including an independent Gaussian example.

The three-site problem is a finite test of the coefficient algebra. It does
not supply any of the continuum heat estimates or particle-limit inputs.
"""
from fractions import Fraction as Q
from itertools import product

from flint import arb, arb_series, ctx

ctx.prec = 224
ctx.cap = 5
pi = arb.pi()
phi = 1/(2*pi).sqrt()
mu = 2*phi


def sign(x):
    return int(x > 0)-int(x < 0)


def layer(x, v):
    return abs(x+v)-abs(x)-sign(x)*v


def cancel():
    n = 0
    grid = range(-3, 4)
    for x, y, b, c in product(grid, repeat=4):
        if x == 0:
            continue
        for a in (Q(1, 9), Q(1, 2), Q(7, 8), Q(1)):
            delta = sign(x+b)-sign(x)
            original = delta*(layer(y-a*x, a*x)+c*(sign(y)-sign(y-a*x))+layer(y, c))
            original += (sign(x)-sign(x-a*y))*layer(y, c)
            part1 = (sign(x+b)-sign(a*x+c))*layer(y-a*x, a*x+c)
            part2 = (sign(a*x-y)-sign(x-a*y))*layer(y, c)
            assert original == part1+part2
            if a == 1 and b == c:
                assert original == 0
            if part1:
                assert abs(y-a*x) <= abs(a*x+c) <= abs(c-a*b)
                assert abs(a*x) <= abs(c)+abs(c-a*b)
            if part2:
                assert abs(y) <= abs(c) and abs(a*x) <= abs(y)
                assert abs(y-a*x) <= (1-a*a)*abs(y)
            n += 1
    print("PASS", n, "exact paired cancellations and localization tests")


def integrate_quadratic(f, end):
    # Three interior nodes, exact through degree three, avoiding sign jumps.
    return abs(end)*(2*f(end/4)-f(end/2)+2*f(3*end/4))/3


def profiles():
    n = 0
    for a, b, c in product((Q(0), Q(1, 9), Q(1, 2), Q(7, 8), Q(1)),
                           map(Q, range(-4, 5)), map(Q, range(-4, 5))):
        def first(z):
            v = (a*z-c)/2
            return abs(a*z+c)*(sign(z+b)-sign(z))*layer(v-a*z, a*z+c)

        def second(v):
            z = a*v/2
            return abs(a*v)*(sign(z)-sign(z-a*v))*layer(v, c)

        area = integrate_quadratic(first, -b)+integrate_quadratic(second, -c)
        target = 2*a*a*b**3/3-2*a*b*b*c+2*b*c*c-2*a*c**3/3
        assert area == target
        if a == 1:
            assert area == 2*(b-c)**3/3
        n += 1
    print("PASS", n, "exact two-variable profile integrals")


def orthant(c, i=0):
    """Gaussian integral of x_i over the positive orthant with covariance c."""
    answer = 0
    for j in range(3):
        k, l = [s for s in range(3) if s != j]

        def residual(a, b):
            return c[a][b]-c[a][j]*c[j][b]/c[j][j]

        rho = residual(k, l)/(residual(k, k)*residual(l, l)).sqrt()
        answer += c[i][j]*phi/c[j][j].sqrt()*(arb(1)/4+rho.asin()/(2*pi))
    return answer


def direct(a):
    """Formal expansion of the exact sign-constrained inverse, independent of (5)."""
    r = arb_series([0, 1])
    output = 0
    for signs in product((-1, 1), repeat=3):
        term = [[arb_series([signs[i]*int(i == j)]) for j in range(3)] for i in range(3)]
        m = term
        for _ in range(4):
            term = [[r*signs[i]*(term[(i+1) % 3][j]-term[i][j])
                     for j in range(3)] for i in range(3)]
            m = [[x+y for x, y in zip(u, v)] for u, v in zip(m, term)]
        cov = [[sum(m[i][j]*m[k][l]*(1 if j == l else a)
                    for j, l in product(range(3), repeat=2))
                for k in range(3)] for i in range(3)]
        output += orthant(cov)
    return output/mu


def coefficient(a):
    """The same example via (2)-(5), using the cyclic permutation for A."""
    s2 = s4 = 0
    for signs in product((-1, 1), repeat=3):
        cov = [[arb(1) if i == j else signs[i]*signs[j]*a
                for j in range(3)] for i in range(3)]
        x = [signs[i]*orthant(cov, i) for i in range(3)]

        def recur(z, y):
            return [signs[(i+1) % 3]*z[(i+1) % 3]-y[(i+1) % 3]+y[i] for i in range(3)]

        z = [signs[(i+1) % 3]*x[(i+1) % 3] for i in range(3)]
        w = recur(z, x)
        u = recur(w, z)
        v = recur(u, w)
        s2 += signs[0]*w[0]
        s4 += signs[0]*v[0]

    q2 = q4 = 0
    variance = 1-a*a
    for s, t in product((-1, 1), repeat=2):
        rho = s*t*a/(1+a)
        # Second moments in the corresponding quadrant after one zero.
        x2 = variance*(arb(1)/4+(rho.asin()+rho*(1-rho*rho).sqrt())/(2*pi))
        xy = variance*(rho*(arb(1)/4+rho.asin()/(2*pi))+(1-rho*rho).sqrt()/(2*pi))
        d = a*s
        p_w = s*(xy-x2)
        shift_square = x2+(1+a)**2*x2-2*(1+a)*xy
        p_v3 = 2*x2-(1+s*t)*xy
        b0 = 1-a+a*s*t
        j, k = t, s*t
        q2 += x2
        q4 += shift_square+2*p_v3-x2*b0+j*(2*p_w-x2*d)+k*x2
    q4 -= 3*variance**2/12
    residual = 1-2*a*a/(1+a)
    pair = phi**2/variance.sqrt()*(-2*a/3)*(2*mu*residual*residual.sqrt())
    c2 = (s2+phi*q2)/mu-1
    c4 = (s4+phi*q4+pair)/mu-1-c2
    return c2, c4, pair/mu


def cyclic_model():
    nonzero = 0
    for j in range(-7, 16):
        a = arb(j)/16
        q = direct(a)
        c2, c4, pair = coefficient(a)
        for i, expected in enumerate((1, 0, c2, 0, c4)):
            difference = q[i]-expected
            assert difference.contains(0) and abs(difference) < arb(10)**(-50)
        if j:
            assert not (q[4]-c4+pair).contains(0)
            nonzero += 1
    print("PASS 23 exact-model Taylor comparisons at 224 bits,",
          nonzero, "detect omission of the two-point contribution")



def rank_one():
    """Independent curvature check for A f = E f, with the true absolute value."""
    for j in range(-12, 13):
        x = arb(j)/32
        density = phi*(-x*x/2).exp()
        g = (x/arb(2).sqrt()).erf()
        f = 2*density+x*g
        theta = x/f
        beta, den = 1-theta**2, 1-theta*g
        assert abs(theta) < arb(1)/2 and den > 0
        xp = f/den
        # Direct evaluation of mu R''/2 by differentiating x = theta f(x).
        exact = (density*xp*xp+g*g*xp)/den
        m = f/beta
        mp = (g*xp+2*theta*m)/beta
        sf = g*mp+m-theta*g*m+2*theta*(mp-g*(m+theta*mp))
        bulk = (sf-theta**2*g*mp)/(beta*den)
        surface = density*xp*xp/(beta*den)
        diff = beta*(bulk+surface)-2*theta*mp-m-exact
        assert diff.contains(0) and abs(diff) < arb(10)**(-50)
        assert not (diff-beta*surface).contains(0)

    def response(x):
        return (x/arb(2).sqrt()).erf(), 2*phi*(-x*x/2).exp()

    theta = arb_series([0, 1])
    x = arb_series([0])
    for _ in range(5):
        g, p = response(x)
        x = theta*(x*g+p)
    g, p = response(x)
    value = (x*g+p)/mu
    slope = g*value/(1-theta*g)
    for i, target in enumerate((1, 0, mu**2/2, 0, 11*mu**4/24)):
        d = value[i]-target
        assert d.contains(0) and abs(d) < arb(10)**(-50)
        if i:
            d = slope[i-1]-i*target
            assert d.contains(0) and abs(d) < arb(10)**(-50)
    print("PASS rank-one curvature at 25 levels, all detect the missing surface term")
    print("PASS independent rank-one Taylor coefficients of the ratio and its slope")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    cancel()
    profiles()
    cyclic_model()
    rank_one()
