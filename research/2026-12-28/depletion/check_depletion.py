"""Finite checks for Deep-Depletion.tex. Run with Python 3.10+ and SymPy.

These calculations test identities and leading constants, not the PDE inputs.
No sampling. The scale table uses ell = log(R)/2 and avoids overflow.
"""
import math
import sympy as sy

if not __debug__:
    raise RuntimeError("enable assertions")

checked = 0


def same(x, y):
    global checked
    z = sy.simplify(sy.together(x-y))
    assert z == 0, z
    checked += 1


D, d, k, v, R, ell, S = sy.symbols("D d k v R ell S", positive=True)
r, a, b, t, u, p, m, beta = sy.symbols("r a b t u p m beta", positive=True)
A = D*R**2/(k*ell**2)
B = 4*D*R/ell
M = sy.sqrt(S/v)*D*R**2/(k*ell**sy.Rational(3, 2))
L = 2*sy.sqrt(v)*k*sy.sqrt(ell)/(sy.sqrt(S)*B)
# Shift and independent path calculations.
same((S*A**2*ell)/(2*v), M**2/2)
same((M**2/2).subs(S, 2*sy.pi**2), 8*sy.pi**2*D**2*R**4/(v*k**2*(2*ell)**3))
same(sy.sqrt(k*A/D)*ell, R)
same((B/(2*r))**2/(4*D), k*A/r**2)
same((B/(16*D))*(2*ell), R/2)
same(2*r/B/(S*r**3), 2/(S*B*r**2))
same((2/(S*B*r**2))**2*S*r**3, 4/(S*B**2*r))
same(4*ell/(S*B**2)*k**2*v, L**2)
same(L*M, R/2)
same((R/2)**2/(2*L**2), M**2/2)
same(sy.sqrt(v)*M/(sy.sqrt(S*ell)*r**2), A/r**2)
# For kinetic fraction x the exponent is proportional to x^2*(1-x)^2.
x = sy.symbols("x", positive=True)
same(1-16*x**2*(1-x)**2, (2*x-1)**2*(1+4*x*(1-x)))
print("PASS independent path, radial, shift and Gaussian constants", checked)

def lap4(f):
    return sy.diff(f, r, 2)+3*sy.diff(f, r)/r


prim = (sy.log(m**2+r**2)+m**2/(m**2+r**2))/2
same(sy.diff(prim, r), r**3/(m**2+r**2)**2)
phi = (m**2+r**2)**(p/2)
same(lap4(phi)/phi, 4*p/(m**2+r**2)+p*(p-2)*r**2/(m**2+r**2)**2)
same(p*(p+2)/(m**2+r**2)-lap4(phi)/phi, p*(p-2)*m**2/(m**2+r**2)**2)
eps = sy.symbols("eps", positive=True)
gap = (1-eps/4)*(1+eps)**2-(1+eps/2)**2
same(gap, eps*(3+eps*(1-eps))/4)
K, kappa, tau = sy.symbols("K kappa tau", positive=True)
F = (beta/(tau+beta))**(2*K)*sy.exp(-r**2/(4*(tau+beta)))
same((tau+beta)*(sy.diff(F, tau)-kappa*lap4(F))/F,
     -2*K+2*kappa+(1-kappa)*r**2/(4*(tau+beta)))
same((4*K-4)/2, 2*(K-1))
ci, z = sy.symbols("C z", positive=True)
vmax = z-27*ci*z**4
critical = (108*ci)**(-sy.Rational(1, 3))
same(sy.diff(vmax, z).subs(z, critical), 0)
same(vmax.subs(z, critical), 3*critical/4)
print("PASS barrier, heat comparison, inverse moments. Total identities", checked)

# Finite scale diagnostics using D=1, m=4 and a0=1/4.
# Measure each cost against the corresponding leading expression.
print("ell     path/(R/2)    radial_L2_sq    shift_integral/ell    logL/ell")
ratios = []
for l in (16, 64, 256, 1024, 4096, 16384):
    log_b = 2*l+math.log(4/l)
    log_l = l-2*math.log(l)
    y = math.exp(-2*(log_l-math.log(4)))
    path = (2/l)*(1+(log_b-math.log(4))/4)
    norm = (log_b-math.log(4))/(2*l)
    shift = (log_l-math.log(4)+(math.log1p(y)+y/(1+y)-1)/2)/l
    ratios.append((path, norm, shift, log_l/l))
    print(f"{l:5}  {path:12.8f}  {norm:14.8f}  {shift:20.8f}  {log_l/l:10.8f}")
for col in zip(*ratios):
    assert 0 < col[0] and all(abs(a-1) > abs(b-1) for a, b in zip(col[2:], col[3:]))
    assert 0.998 < col[-1] < 1
print("PASS six finite scales (diagnostic only)")
