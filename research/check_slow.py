"""Reproduce scalar and Gaussian checks for Slow-Transfer.tex.

Use the repository requirements. No simulated particle paths are used.
These checks do not establish the analytic bounds or a numerical threshold.
"""

from fractions import Fraction as Q
from flint import arb as R, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 224


def heat():
    r, h, H = S.symbols("r h H", positive=True)
    x, y = S.symbols("x y", real=True)
    kernel = S.exp(-r*r/(4*h))/(4*S.pi*h)**2

    def lap(f):
        return S.diff(f, r, 2)+3*S.diff(f, r)/r

    newton = 1/(4*S.pi**2*r**2)
    assert S.simplify(lap(kernel)-S.diff(kernel, h)) == 0
    assert S.simplify(lap(newton)) == 0
    primitive = newton*S.exp(-r*r/(4*h))
    assert S.simplify(S.diff(primitive, h)-kernel) == 0
    assert S.limit(primitive, h, 0) == 0
    assert S.limit(primitive, h, S.oo) == newton
    assert S.simplify(lap(primitive)-kernel) == 0
    # Shifted heat kernel at x versus the larger kernel at x-y.
    gap = (x-y)**2/H-x*x/h-y*y/(H-h)
    assert S.factor(gap) == -((H-h)*x+h*y)**2/(H*h*(H-h)) or (
        S.cancel(gap+((H-h)*x+h*y)**2/(H*h*(H-h))) == 0
    )
    nu = Q(1, 16)
    assert nu-1+2*(2*nu+nu) == -Q(9, 16)
    assert nu*(1+nu)-nu == Q(1, 256)
    print("PASS radial heat, accumulated kernel, translation and deletion exponents")


def loss():
    # Exact dyadic tests at m = 2^(16j), n = m^nu. After division by
    # deterministic constants take A <= m+x and B <= n+y in (15).
    count = 0
    for j in range(17):
        n, m = 2**j, 2**(16*j)
        for i in range(-20, 25, 2):
            x = Q(2)**i
            for k in range(-18, 28, 2):
                y = Q(2)**k
                lhs = Q(n, m)*(m+x)*(1+(n+y)/n)
                rhs = 5*(n+x*x+y*y/n)
                assert lhs <= rhs
                count += 1
    # Discrete counterpart of the Schur split with m=2^j.
    for j in range(80):
        m = 2**j
        core = sum(min(1+j, Q(m, 2**abs(i))) for i in range(-j, j+1))
        # Sum of both geometric tails, each starting at 1/2.
        assert core+2 <= 4*(j+1)**2
    print("PASS", count, "exact rational loss bounds and 80 two-sided Schur sums")


def potentials():
    a, b, be, w, z, u = S.symbols("a b beta w z u")
    F = (a-be*b)/(1-be)
    lap = (a-b-w)/(1-be)
    assert S.cancel(F-be*lap-a-be*w/(1-be)) == 0
    assert S.cancel(F-lap-b-w/(1-be)) == 0
    # The common reference removes both the noise and the mean differences.
    d = S.symbols("d")
    a2, b2 = S.symbols("a2 b2")
    A, B = a-a2, b-b2
    Ft, D = (A-be*B)/(1-be), (A-B)/(1-be)
    assert S.cancel(Ft-be*D-A) == 0
    assert S.cancel(Ft-D-B) == 0
    # Chain rule at a point and the two killing terms in (42).
    for sign, killing, source in ((1, b2, S.exp(u)*b-b2),
                                  (-1, b, S.exp(-u)*b2-b)):
        f = S.exp(sign*u)-1
        lhs = S.diff(f, u)*(Ft-D)-S.diff(f, u, 2)*z+killing*f
        assert S.cancel(lhs-source+S.exp(sign*u)*z) == 0
    Vs, Vr, Fm, Xi = S.symbols("Vs Vr Fm Xi")
    # u is log(r/s), d the fixed initial shift.
    path = Fm+Vr-Vs-Xi
    assert S.expand(u+Vr+d+Fm-u-path-(Vs+d+Xi)) == 0
    print("PASS reference potential, both generators, path sign, two absorbing equations")


def two_centers():
    # Two independent local pairs of Gaussian coordinates and a fifth,
    # independent exterior coordinate. Local observables are quadratic
    # exponent-score derivatives. The off-site kernels enter at second order.
    x, y, A, B, C, D, P, Q0, U, V, Z, W = S.symbols("x y A B C D P Q U V Z W")
    g = S.Matrix([A, B, U, V, Z])
    h = S.Matrix([P, Q0, C, D, W])
    local_x, local_y = S.Matrix([1, 2, 0, 0, 0]), S.Matrix([0, 0, 3, -1, 0])
    # Gaussian expectation of the two tilted factors, normalized by
    # exp(g dot h). The linear terms make each score centered separately.
    arg = -g-h+x*local_x+y*local_y
    e = (arg.dot(arg)-g.dot(g)-h.dot(h))/2-g.dot(h)
    e += x*local_x.dot(g)+y*local_y.dot(h)
    e -= (x*x*local_x.dot(local_x)+y*y*local_y.dot(local_y))/2
    assert S.expand(e+x*local_x.dot(h)+y*local_y.dot(g)) == 0
    f = S.exp(S.expand(e))
    for i in range(1, 5):
        for j in range(1, 5):
            val = S.diff(f, x, i, y, j).subs({x: 0, y: 0})
            assert S.expand(val-(-P-2*Q0)**i*(-3*U+V)**j) == 0
    print("PASS two-center Gaussian cancellation for 16 pairs of polynomial scores")


def rectangle(a, b, c, d):
    return (((b+c)*(a+d))/((a+c)*(b+d))).log()


def amplitude():
    # Unit covariance before the factor lambda^2/(16*pi^2).
    a, b, c, d = S.symbols("a b c d", positive=True)
    formula = S.log((b+c)*(a+d)/((a+c)*(b+d)))
    assert S.simplify(S.diff(formula, b, d)-1/(b+d)**2) == 0
    assert S.simplify(formula.subs(a, b)) == 0
    assert S.simplify(formula.subs(c, d)) == 0
    count = 0
    one = R(1)
    for j in (2, 3, 5, 7, 11, 16, 24, 32, 48, 64, 128, 512):
        K = R(2)**j
        beta = one/K
        for D in (3, 7, 14, 16, 33, 57, 128):
            s = beta**D
            V = rectangle(s, one, s, one)
            large = rectangle(beta, one, beta, one)
            fine = rectangle(s, beta, s, beta)
            cross = rectangle(s, beta, beta, one)
            assert (V-large-fine-2*cross).contains(0)
            assert 0 < cross < 1
            assert (V-(D*K.log()+2*(one+s).log()-R(4).log())).contains(0)
            diff = rectangle(s*s, one, s*s, one)-V
            error = diff-D*K.log()-2*((one+s*s)/(one+s)).log()
            assert error.contains(0) and abs(error) < R(2)**-160
            count += 1
    p, k = S.symbols("p k", positive=True)
    # Splitting off the normalized p-tilt in (55).
    assert S.expand(-p*k/2-(-p*p*k/2+k*p*(p-1)/2)) == 0
    assert Q(2, 3)+Q(1, 8) < 1
    assert Q(1, 2) == Q(1, 3)+Q(2, 3)/4
    print("PASS", count, "Gaussian interval decompositions and variance slopes at 224 bits")


def check_powers():
    for P in range(1, 41):
        A = 7*P
        J = A+2*P+12
        assert 2*P+4-J+(A+1) == -7
        assert 2*P-2*(P+2) == -4
        assert 2*P-(2*P+12) == -12
    for p in range(2, 257):
        weight = Q(1, 2*p-1)
        assert weight/2+(1-weight)/(4*p) == Q(1, 2*p)
        assert weight/2 > Q(1, 4*p)
    print("PASS 40 radius choices, 255 interpolation powers and moment normalization")


if __name__ == "__main__":
    heat()
    loss()
    potentials()
    two_centers()
    amplitude()
    check_powers()
