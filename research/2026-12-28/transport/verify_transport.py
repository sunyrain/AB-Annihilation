#!/usr/bin/env python3
"""Exact algebra for Quadratic-Transport.tex. Python 3.12, SymPy 1.14.

These checks verify identities and explicit sign decompositions. They cannot
check comparison, convergence, regularity, the particle inputs or uniqueness.
Jiangjie Qiu, with OpenAI Codex assistance. CC BY 4.0.
"""
import sympy as sy

if not __debug__:
    raise RuntimeError("enable assertions")

one = sy.Integer(1)
K, z, d, p, q, m = sy.symbols("K z d p q m", positive=True)
x, a, v, u = sy.symbols("x a v u", positive=True)
count = 0


def identity(lhs, rhs=0):
    global count
    gap = sy.factor(sy.cancel(lhs - rhs))
    assert gap == 0, gap
    count += 1


def radial():
    # d ranges from 1 to K, and both endpoints have to work.
    # The one-ball lower test has residual -2(K-d) - (d-1)z.
    identity(-2*K + 2*d + (1-d)*z, -2*(K-d) - (d-1)*z)
    nu = 1 + one/(4*K)
    f = sy.exp(-z)
    g = sy.exp(-1 + one/(2*K) - z/(2*K))/z

    def op(h):
        return (nu*h + z*sy.diff(h, z)
                + d*(z*sy.diff(h, z, 2) + 2*sy.diff(h, z)))/h

    # On z <= 1 the second term is nonpositive and nu < 2.
    identity(op(f), nu - 2 + (d-1)*(z-2))
    # On z >= 1 both terms are nonpositive.
    identity(op(g), (1-z)/(4*K) - (K-d)*z/(4*K**2))
    identity(g.subs(z, 1), f.subs(z, 1))
    identity((sy.diff(g, z)/g - sy.diff(f, z)/f).subs(z, 1), -one/(2*K))
    identity(2*nu, 2 + one/(2*K))
    print("PASS radial pieces, join and strict gain 1/(2 K)")


def extension():
    r = (K-1)/(K+1)
    C = (1-r)/2
    gap = (2-(K-1)*p)/(2*(K+1))
    identity(C - p*r/2, gap)
    identity(1-C-(p+2)*r/2, gap)
    # Spatial Hessian in the heat extension, with a=-p.
    # u,v are independent variables here, v need not be positive.
    A = -p
    psi = C*u**A + A*r*u**(A-1)*v/2
    identity(sy.diff(psi, u, 2)/(A*(A-1)*u**(A-2)),
             C + (A-2)*r*v/(2*u))
    identity(2*sy.diff(psi, u, v)/(A*(A-1)*u**(A-2)), r)
    identity(sy.diff(psi, v, 2))
    print("PASS mixed-gradient cancellation and inverse-power range")


def scalar():
    U, Z, d0, lam = sy.symbols("U Z d0 lam", positive=True)
    # L applied to ((1+d0)U-Z), where L U=-lambda U^2, L Z=-lambda Z^2.
    residual = -(1+d0)*lam*U**2 + lam*Z**2
    identity(residual+lam*(U+Z)*((1+d0)*U-Z), lam*d0*U*Z)
    # The source comparison Z=L V-lambda L^2 W.
    L, V, W = sy.symbols("L V W", positive=True)
    sub = L*V-lam*L**2*W
    identity((L*V)**2-sub**2, lam*L**2*W*(L*V+sub))
    print("PASS scalar subsolution and ratio contraction identities")


def profile():
    # Independent angle alpha and logarithmic slope derivative alpha'.
    al = sy.Symbol("alpha", real=True)
    A = 1+m
    D = (K+1)/2
    Z = 1-al**2
    alprime = Z*(1-d)
    aa = m*(1+al)**2+2*(1+al)-alprime
    bb = m*(1-al)**2+2*(1-al)-alprime
    ab = m*Z+alprime
    identity(aa, A*(1+al)**2+d*Z)
    identity(bb, A*(1-al)**2+d*Z)
    identity(ab, (A-d)*Z)
    identity(K*aa*bb - D**2*ab**2,
             Z*(4*K*A*d - (K-1)**2*(A-d)**2*Z/4))
    identity((1+al)**2*bb/(d*A*Z), Z/d+(1+al)**2/A)
    chi = (K-1)**2*(A-d)**2/(16*K*A*d)
    identity(sy.diff(chi, d), (K-1)**2*(d**2-A**2)/(16*K*A*d**2))
    # s=sqrt K, s>1. Second root for m is negative.
    s = sy.Symbol("s", positive=True)
    boundary = sy.factor(chi.subs({K:s**2, d:1})-1)
    identity(boundary, (m*(s-1)**2-4*s)*(m*(s+1)**2+4*s)/(16*s**2*(1+m)))
    identity((3+2*sy.sqrt(2))**2, 17+12*sy.sqrt(2))
    print("PASS Hessian determinant, heat-test multiplier and sharp endpoint")


def construction():
    L = sy.Symbol("L", positive=True)
    xi = sy.Symbol("xi", real=True)
    t = sy.sqrt(L**2+xi**2)
    alpha = xi/(1+t)
    identity(sy.diff(t - sy.log(1+t), xi), alpha)
    identity(sy.diff(alpha, xi)/(1-alpha**2), (1+L**2/t)/(1+L**2+2*t))
    # The difference after multiplying by the positive denominator.
    identity((1+L**2+2*v) - (1+L)*(1+L**2/v),
             (v-L)*(2*v+L+L**2)/v)
    # At v=xi=x>=0 the reaction margin is exp(-x)(exp(2x)-1-2x)/2.
    identity((sy.exp(x)-(1+x)*sy.cosh(x)+x*sy.sinh(x)).rewrite(sy.exp),
             sy.exp(-x)*(sy.exp(2*x)-1-2*x)/2)
    # Explicit family for s=sqrt(K)>1: m=1/(s-1), L=s-1 gives
    # A/d0=s^2/(s-1)^2 strictly below (s+1)^2/(s-1)^2.
    s = sy.Symbol("s", positive=True)
    identity((1+one/(s-1))/((s-1)/s), s**2/(s-1)**2)
    identity((s+1)**2-s**2, 2*s+1)
    print("PASS explicit profile, curvature and reaction margin")


if __name__ == "__main__":
    radial()
    extension()
    scalar()
    profile()
    construction()
    print("PASS", count, "exact symbolic identities")
