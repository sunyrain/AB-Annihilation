"""Reproduce the scalar checks for Freezing-Law.tex, 20 December 2026.

No sampling, PDE solver or numerical extrapolation is used. The checks
do not prove the limiting, probabilistic or compactness arguments.
"""

from fractions import Fraction as Q
from flint import arb as R, ctx
import sympy as S

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec = 224


def potential():
    a, b, beta, m, w, d, dt, tau, v = S.symbols(
        "a b beta m w d dt tau v", real=True)
    # The two identities in (8) fix dt and the Laplacian d.
    identities = {dt: a-m-tau*w+beta*d, d: (a-b-tau*w)/(1-beta)}
    for sign in (-1, 1):
        total = ((dt+sign*beta*d).subs(dt, identities[dt])
                 .subs(d, identities[d]))
        if sign == -1:
            assert S.expand(total-a+m+tau*w) == 0
        else:
            residual = ((1+beta)*a-(1-beta)*(m+total)
                        -(1+beta)*tau*w-2*beta*b)
            assert S.cancel(residual) == 0
    # The variance before centering J in Section 4.1.
    p, W, U, c = S.symbols("p W U c", real=True)
    assert S.expand((W+U+2*c)/2-W/2-U/2-c) == 0
    assert S.expand(p*p*W/2-p*W/2-p*(p-1)*W/2) == 0
    k = S.symbols("k", positive=True)
    q = 4/(2-k)
    margin = S.cancel(1/q-k/(2*(q-1)))
    assert S.cancel(margin - 1/(q*(q-1))) == 0
    print("PASS both moving heat lags, Gaussian normalization, endpoint margin")


def covariance():
    # Mixed derivative gives the two-variable primitive of the kernel.
    r, v, u, s, h = S.symbols("r v u s h", positive=True)
    assert S.simplify(S.diff(-S.log(u+v), u, v)-1/(u+v)**2) == 0
    assert S.simplify(S.diff(-S.log(u+v+r), u, v)-1/(u+v+r)**2) == 0
    # l(u)=s(2-u). Integrate with the exact affine correction.
    primitive = -S.log((1-s)*u+v+2*s)/(1-s)
    target = 1/(u+v+s*(2-u))**2
    assert S.cancel(S.diff(primitive, u, v)-target) == 0
    # The time integral of the heat kernel in four dimensions.
    heat = (4*S.pi*h)**(-2)*S.exp(-r**2/(4*h))
    newton = 1/(4*S.pi**2*r**2)
    antiderivative = newton*S.exp(-r**2/(4*h))
    assert S.simplify(S.diff(antiderivative, h)-heat) == 0
    assert S.limit(antiderivative, h, 0) == 0
    assert S.limit(antiderivative, h, S.oo) == newton
    for d in range(1, 193):
        s = R(2)**(-d)
        n = -s.log()
        I = n + 2*((1+s)/2).log()
        J = ((2*s-s*s+2*s)*(2+s)/((1+3*s-s*s)*(1+2*s)))
        J = -J.log()/(1-s)
        assert 0 < J < I < n
        assert n-I < 2*R(2).log()
        assert I-J < 1
    print("PASS Gaussian covariance identities and 192 affine-lag enclosures")


def geometry():
    M, z, r = S.symbols("M z r", nonnegative=True)
    # z=|zeta|^2 <= M/2 and r=|frequency|^2. Maximize over z.
    residual = 4*M*(M+r)-((M+z)**2+4*z*r)
    square = ((M/2-z)*(2*M+M/2+z+4*r)
              + 7*M**2/4+2*M*r)
    assert S.expand(residual-square) == 0
    # Shifted Fourier heat operator in the weighted energy.
    v, d, f, c = S.symbols("v d f c", real=True)
    original = (S.diff(S.exp(c*v)*S.Function('P')(v), v, 2)
                - 2*c*S.diff(S.exp(c*v)*S.Function('P')(v), v)
                + c**2*S.exp(c*v)*S.Function('P')(v))
    assert S.simplify(original - S.exp(c*v)
                      * S.diff(S.Function('P')(v), v, 2)) == 0
    # In four dimensions d=beta*u, l^2=R*d, t=D*l^2.
    d, R0, D = S.symbols("d R D", positive=True)
    l = S.sqrt(R0*d)
    t = D*l*l
    assert S.simplify((R0*d)**2/(R0*d*t)-1/D) == 0
    assert S.simplify(S.sqrt(t)*l/(R0*d)-S.sqrt(D)) == 0
    assert S.simplify(d*S.sqrt(R0)**2-l*l) == 0
    print("PASS tilted energy multiplier and all scale factors in (24)-(27)")


def recurrence():
    # Exact checks on all stationary binary words up to length 10.
    count = 0
    for n in range(1, 11):
        for code in range(2**n):
            word = [(code >> j) & 1 for j in range(n)]
            numerator = n*sum(word)
            for j in range(1, n):
                pairs = sum(x*word[(i+j) % n] for i, x in enumerate(word))
                numerator += 2*(n-j)*pairs
            assert numerator == n*sum(word)**2
            count += 1
    print(f"PASS {count} stationary word tests for recurrence, no independence")


def optimize():
    x, r, h = S.symbols("x r h", nonnegative=True)
    F = 1-r*r+2*x*r
    assert S.expand(1+x*x-F-(r-x)**2) == 0
    assert S.expand(2*x-F-(1-r)*(2*x-1-r)) == 0
    assert S.diff(1+x*x, x).subs(x, 1) == S.diff(2*x, x)
    for opt in (x, 1):
        m = F.subs(r, opt)
        # The Gaussian standard deviation rate is 1/(4*pi).
        tau = 4*S.sqrt(2)*S.pi*x
        alpha = 4*S.sqrt(2)*S.pi*opt
        noise = S.cancel((1-opt**2-m)/tau)
        assert S.simplify(noise+alpha/(16*S.pi**2)) == 0
        assert S.simplify(opt**2+alpha*noise+alpha**2/(32*S.pi**2)) == 0
    count = 0
    for j in range(1, 97):
        x = Q(j, 32)
        b = min(1, x)
        for i in range(65):
            r = Q(i, 64)
            gap = (1-b*b+2*x*b)-(1-r*r+2*x*r)
            assert gap >= (b-r)**2
            assert (gap == 0) == (b == r)
            count += 1
    cutoff = 4*R(2).sqrt()*R.pi()
    assert 17 < cutoff < 18
    assert (cutoff**2/(32*R.pi()**2)).contains(1)
    print(f"PASS entropy costs, tangent matching and {count} rational pressure gaps")
    print("threshold", cutoff.str(24))


if __name__ == "__main__":
    potential()
    covariance()
    geometry()
    recurrence()
    optimize()
