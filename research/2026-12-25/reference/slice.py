# Adapted from Jiangjie Qiu, Density asymptotics for two-species annihilation
# with unequal diffusivities, v2, https://doi.org/10.5281/zenodo.25314881
# CC BY 4.0. The numerical formulas are retained. Local entry points are simplified.
"""Conditional gain of a fixed quadratic test at the three-dimensional interface.

The two angular degrees use normalized gradients and trace-free Hessians.
Run with Python 3 and python-flint 0.9.0.
"""
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

ctx.prec = 80
N = 384
pi = arb.pi()
sqrt2 = arb(2).sqrt()
b = [arb(1)]
for n in range(1, N + 1):
    b.append(b[-1] * (2*n - 1) / (2*n))


def partial_sum(degree, k=0):
    """Return J_N for degree 0, or F_{degree,k,N} for degree 1 or 2."""
    def integrand(x, analytic):
        def root(y):
            return y.sqrt(analytic=analytic)

        z = 1 - x**4
        R = 1 + z
        A = x**3 * root(root(R))**3
        U = A*A
        t = 2 + k*(4/(3-z) - 1)
        power = acb(1)
        total = acb(0)
        for n in range(N):
            L = (2*n + t)*z
            D = 1 + L
            term = power*b[n]/(D**2*root(D))
            if degree:
                term *= (degree - 3*L/2)/D**degree
            total += term
            power *= U
        total *= 4*x**3*root(R)*A
        if not degree:
            return 3*total/2
        H = 2*sqrt2/(3-z)
        return total*z**(degree-1)*R**degree*root(H)**((3+2*degree)*k)

    tol = arb(1) / 2**29
    value = acb.integral(integrand, 0, 1, rel_tol=tol, abs_tol=tol)
    if not value.is_finite() or not value.imag.contains(0):
        raise ArithmeticError("Integration did not yield a real enclosure")
    return value.real


J_N = partial_sum(0)
F0, F1, F2 = (partial_sum(1, k) for k in range(3))
G0, G1, G2 = (partial_sum(2, k) for k in range(3))
J_lower = J_N + b[N]*(1 - sqrt2*(arb(3)/(2*(N+1)))**arb("0.75"))
J_upper = J_N + b[N]*(1 + arb(1)/(2*(N+1)))
M_N = 7*F0 - 4*F1 - 2*F2
H_N = 5*G0 - 2*G1 - 2*G2
# Integration by parts for the gradient trial, and absolute tails for
# the Hessian trial. In both, U^(3n/2) <= .91^n when z >= 1/4.
assert N >= 384 and 200*N**3*91**N <= 100**N and 91*(N+1)**3 <= 100*N**3
assert (arb(15)/16)**arb("1.5") < arb(".91")
assert 9*arb(2)/15*(arb(5)/4)**arb("2.5")*(8*sqrt2/11)**7 < arb("2.56")
assert 9*arb(2)/15*arb(2)**arb("2.5")*sqrt2**7 < 77
assert 256*100**N + 7700*91**N < 300*100**N
M_lower = M_N - 6*b[N]/(N-1)
H_lower = H_N - 3*b[N]/N
g = (2*sqrt2/3)**arb("2.5")
h = (2*sqrt2/3)**arb("3.5")
w = 61 - 40*g - 20*g**2
w2 = 31 - 12*h - 18*h**2
for name in ("J_N", "F0", "F1", "F2", "G0", "G1", "G2", "M_N", "H_N",
             "J_lower", "J_upper", "M_lower", "H_lower", "w", "w2"):
    print(name, globals()[name])
assert arb(".80954") < J_N < arb(".809543")
assert arb(".83768") < J_lower < J_upper < arb(".8384")
assert M_N > arb(".58953") and H_N > arb(".16304")
assert M_lower > arb(".589") and H_lower > arb(".1628")
assert 0 < w < arb("11.578") and 0 < w2 < arb("9.317")
lower = (J_lower**2 + 3*M_lower**2/(2*w) + 5*H_lower**2/(2*w2))/pi
j, c, d = arb(".8376"), arb(".0254"), arb(".0087")
var = 6*c*c*arb("11.578") + 10*d*d*arb("9.317")
gain = (2*j*arb(".83768") - j*j + 6*c*arb(".589") + 10*d*arb(".1628") - var)/pi
norm = (2*(j*j + var)/pi).sqrt()
print("Projection lower bound for A", lower)
print("Fixed test gain (lower)", gain)
print("Fixed test L2 norm (upper)", norm)
assert lower > arb(".2399") and gain > arb(".2399") and norm < arb(".693")
