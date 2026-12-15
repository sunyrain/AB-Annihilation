"""Certified lower bound for E[Y**2 | X=0] / 2 in dimension three.

Run with Python 3 and python-flint 0.9.0.  All enclosures use Arb.
The input field has point variance one at time one.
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
    b.append(b[-1] * (2 * n - 1) / (2 * n))


def partial_sum(k):
    """Return J_N for k=-1, or F_{k,N} for k in {0,1,2}."""
    def integrand(x, analytic):
        def root(y):
            return y.sqrt(analytic=analytic)

        # z = 1 - x**4 removes the fractional powers at z = 1.
        z = 1 - x**4
        R = 1 + z
        A = x**3 * root(root(R))**3    # (1-z**2)**(3/4)
        U = A * A
        t = 2 if k == -1 else 2 + k * (4 / (3 - z) - 1)
        power = acb(1)
        total = acb(0)
        for n in range(N):
            L = (2 * n + t) * z
            D = 1 + L
            term = power * b[n] / (D**2 * root(D))
            if k >= 0:
                term *= (1 - 3 * L / 2) / D
            total += term
            power *= U
        total *= 4 * x**3 * root(R) * A
        if k == -1:
            return 3 * total / 2
        H = 2 * sqrt2 / (3 - z)
        return total * R * root(H)**(5 * k)

    tol = arb(1) / 2**27
    value = acb.integral(integrand, 0, 1, rel_tol=tol, abs_tol=tol)
    if not value.is_finite() or not value.imag.contains(0):
        raise ArithmeticError("Integration did not yield a real enclosure")
    return value.real


J_N, F0, F1, F2 = (partial_sum(k) for k in (-1, 0, 1, 2))
J_lower = J_N + b[N] * (1 - sqrt2 * (arb(3) / (2 * (N + 1)))**arb("0.75"))
M_N = 7 * F0 - 4 * F1 - 2 * F2
# M summands after integration by parts, for n >= N, are bounded below
# by -5/n^2 - 200*n*(91/100)^n >= -6/n^2 before multiplication by b_n.
assert N >= 384 and 200*N**3*91**N <= 100**N and 91*(N+1)**3 <= 100*N**3
M_loss = 6 * b[N] / (N-1)
M_lower = M_N - M_loss
g = (2 * sqrt2 / 3)**arb("2.5")
w = 61 - 40 * g - 20 * g**2
for name in ("J_N", "F0", "F1", "F2", "M_N", "J_lower", "M_loss", "M_lower", "w"):
    print(name, globals()[name])
if not (J_lower > arb("0.8376") and M_lower > arb("0.5876") and 0 < w < arb("11.578")):
    raise ArithmeticError("Insufficient precision for the intermediate bounds")
A_lower = (J_lower**2 + 3 * M_lower**2 / (2 * w)) / pi
A_rounded = (arb("0.8376")**2 + 3 * arb("0.5876")**2 / arb("23.156")) / pi
print("A_lower", A_lower)
print("A_rounded", A_rounded)
if not A_rounded > arb("0.2375"):
    raise ArithmeticError("Insufficient margin for the final bound")
