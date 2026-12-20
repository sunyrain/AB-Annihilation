"""Independent checks for Chaos-Limit.tex.

Exercises the scalar equation, scaling, negative-norm exponents and Gaussian
constants. The probabilistic limits and the PDE estimates require review.
"""

from fractions import Fraction as Q
from flint import arb as R, acb as C, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 224


def algebra():
    a, b, m, beta, noise = S.symbols("a b m beta noise")
    dt = (a-beta*b-noise)/(1-beta)-m
    lap = (a-b-noise)/(1-beta)
    assert S.cancel(dt-lap-b+m) == 0
    assert S.cancel(dt-beta*lap-a+m+noise) == 0
    x, y, r, v, i, j = S.symbols("x y r v i j")
    assert S.expand(x*i+r-y*j-v-((x-y)*i+y*(i-j)+r-v)) == 0
    assert S.expand(x*i-r*y*j-((x-r*y)*i+r*y*(i-j))) == 0
    k, u, w, z = S.symbols("k u w z")
    # z = log(t/r), u = integral of fast density, w = smooth noise integral.
    diff = u-(1+k/2)*z-w
    assert S.expand(-(1+k/2)*z-diff-w+u) == 0
    # The three exponents in a mass-biased cube and a p-tilt.
    p = S.symbols("p")
    assert S.expand((4+k)*r-x-(4*r+k*r+v/2-x-v/2)) == 0
    assert S.expand(-p*x-p*v/2-k*p*(p-1)*z/2 -
                    (-p*x-p*p*v/2+p*(p-1)*(v-k*z)/2)) == 0
    print("PASS two heat generators, source and mean splits, survival and tilt exponents")


def powers():
    assert Q(2, 3)*Q(1, 2)+Q(1, 3)*Q(1, 8) == Q(3, 8)
    assert Q(2, 3)*Q(1, 2)-2*Q(1, 24) == Q(1, 4)
    rho, n = Q(1, 100000), 128
    assert rho*n*(n-1) < 4 and rho*(n-1)/2 < Q(1, 16)
    assert Q(1, 4)+Q(5, 32)-Q(1, 2) < 0
    assert Q(1, 8)-Q(1, 12)/2 == Q(1, 12)
    assert Q(1, 12)/2 == Q(1, 24)
    count = 0
    for i in range(65):
        for j in range(1, 97):
            z, y = Q(j*j, i+1), Q(i, 64)
            assert z*(1-y)**2 <= (1+z)*(1-y)
            count += 1
    for n in range(3, 160):
        p = Q(n-1, 4)
        rate = Q(1, 10*n*n)
        assert n > 4*p and rate*n*(n-1) < 4
        assert 2*p*p*rate < 4
    print("PASS", count, "resolvent inequalities, grid and rate checks, 157 tilt orders")


def covariance(v, s):
    # Integral on [s,1]^2 using the length of the line h+l=w in the square.
    # The lower and upper triangles have weights w-2s and 2-w.
    a, b, c = 2*s, 1+s, R(2)
    i = lambda x, y: (-v / x).ei() - (-v / y).ei()
    j = lambda x, y: ((-v/y).exp()-(-v/x).exp())/v
    return i(a, b)-2*s*j(a, b)+2*j(b, c)-i(b, c)


def short_distance():
    gamma = R.const_euler()
    log2 = R(2).log()
    count = 0
    for k in (8, 12, 16, 24, 32, 40, 48):
        beta = R(2)**(-k)
        s = beta**3
        for i in range(-6, 5):
            r = R(2)**i
            v = beta*r*r/4
            val = covariance(v, s)
            limit = -beta.log()+1+log2-gamma-2*r.log()
            # Dropping both short axes costs at most 2s/v. On [0,1]^2
            # the lower exponential integral and upper triangle each
            # differ from their leading term by at most v.
            assert abs(val-limit) < 2*s/v+2*v
            count += 1
    print("PASS", count, "finite-cutoff covariance enclosures at 224 bits")


def second_prefactor():
    # For kappa = 1/N, substitute r=sqrt(8)*x^N in the radial integral
    # for E|Z1-Z2|^(-2*kappa). Its Jacobian leaves an integer-power
    # integrand. The omitted tail in the gamma variable u=x^(2N)
    # is bounded by integral u exp(-u) from 2^(2N) to infinity.
    gamma = R.const_euler()
    for n in (4, 5, 6, 7, 8):
        kappa = R(1)/n
        integral = C.integral(
            lambda x, _: 2*n*x**(4*n-3)*(-(x**(2*n))).exp(), 0, 2,
            rel_tol=R(2)**(-126), abs_tol=R(2)**(-126),
        )
        cutoff = R(2)**(2*n)
        tail = (1+cutoff)*(-cutoff).exp()
        assert integral.imag.contains(0)
        radial = R(8)**(-kappa)*(integral.real+R(0, tail))
        check = (2*(1-gamma).exp())**kappa*radial
        exact = ((1-gamma).exp()/4)**kappa*(2-kappa).gamma()
        assert check.overlaps(exact) and check.rad() < R(2)**(-100)
    print("PASS 5 radial integrations for d2 against independent gamma evaluations")


if __name__ == "__main__":
    algebra()
    powers()
    short_distance()
    second_prefactor()
