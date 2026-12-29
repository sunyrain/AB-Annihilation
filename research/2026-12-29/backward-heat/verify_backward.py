#!/usr/bin/env python3
"""Outward scalar checks for Backward-Heat.tex.

Jiangjie Qiu, 29 December 2026. CC BY 4.0. OpenAI Codex assisted.
Python 3.12, python-flint 0.9.0. Run python -B verify_backward.py.
No input files. The program checks numerical and finite algebraic steps.
"""
from flint import arb as R, ctx, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("keep assertions enabled")

ctx.prec = 160
one = R(1)
pi = R.pi()
eps = R("1e-6")
p = one + eps
K = 25*one/8
D = 33*one/16
r = 17*one/33
delta = 17*one/8
q = 8*one/3
transition = R(360)


def fmt(x):
    return x.str(12)


def algebra():
    """Exact rational identities independent of the real-ball bounds."""
    def variables(names):
        return fmpq_mpoly_ctx.get(names.split()).gens()

    a, b, u, v, k, Q, eta, h, j = variables("a b u v k Q eta h j")
    c, e, M = (a+u)/2, (b+v)/2, (a*v+u*b)/2
    A, B, m = a-u, b-v, (a*b+u*v)/2
    P = A-B
    LA = -a*b+u*v
    assert LA == -(c+e)*A+c*P
    assert m+M == 2*c*e
    assert M == c*e-A*B/4
    # Multiply the quotient identity by c^3, in units t=1.
    lhs = 2*A*c*c*LA + A*A*c*m - 2*k*(c*h-A*j)**2
    rhs = 2*A*P*c**3 - (2*c*c+M)*A*A*c - 2*k*(c*h-A*j)**2
    assert lhs == rhs
    # Completion at the free backward weight Q.
    assert ((Q-1)*A-eta*P)**2 == ((Q-1)*A)**2+eta**2*P**2-2*eta*(Q-1)*A*P
    # Mixed Laplacians in the adjoint identity.
    assert (c+e)*(k*h-j)-(k*c+e)*(h-j) == (k-1)*(e*h+c*j)
    assert (c+e)**2-2*c*e == c*c+e*e
    # The Hessian numerator after multiplying by A0*d0.
    t, d, G, r0, x = variables("t d G r x")
    full = d*(G+r0*x)**2*(1-r0*x)+t*r0**2*(1-x*x)*(1+r0*x)
    full -= r0**2*(G+r0*x)*(t+d)*(1-x*x)
    n0 = d*G**2+r0**2*(t*(1-G)-d*G)
    n1 = d*r0*(2*G-G**2-r0**2)
    n2 = r0**2*(d*(1-2*G)-t*(1-G)+d*G)
    assert full == n0+n1*x+n2*x*x
    # Ground-state transform above and below the matching point.
    t, k, s, a, f, fp, fpp = variables("t k s a f fp fpp")
    # g=exp(-kt)t^(-s/2) f. Divide by exp(-kt)t^(s/2) and multiply by t.
    L = -k*t-s/2
    L2 = L**2+s/2
    transformed = -(t*t*fpp+2*L*t*fp+L2*f)-(1+s)*(t*fp+L*f)
    transformed += (k*k*t*t-k*(2*a+1)*t)*f
    assert transformed == t*(2*k*t*fp-fp-t*fpp-2*k*a*f)+s*s*f/4
    # g=exp(-kt)t^(1-s). Clear an additional factor t.
    L = -k*t+1-s
    assert -(L**2-1+s)-s*L+t**2-s*t == (k*(2-s)-s)*t-(k*k-1)*t**2
    print("PASS 10 rational polynomial identities")


def scalar_profile():
    """Schur complement after reducing the curvature to 2/3.

    With A=4 and d=2/3, the numerator and denominator are quadratics
    in alpha (the cubic cancels). Test the numerator of the margin at
    the vertex on all of R, an overestimate of the necessary interval.
    """
    A, d, gamma = R(4), 2*one/3, 3*one/5
    drift = one-gamma
    max_c = R(".353")
    for radius, cap, heat_ratio in [
        (R(0), R(".15"), one),
        (one/3, R(".15"), one),
        (7*one/15, R(".265"), 3*one/4),
        (r, max_c, 15*one/22),
    ]:
        h = radius
        L = (A-d)**2/(4*A*d)
        den0, den2 = 1-h*h*(1+L), h*h*L
        # N=(gamma+h*x)^2(1-h*x)/A
        #    + h²(1-x²)[(1-gamma)/d - (gamma+h*x)/A].
        B = drift/d-gamma/A
        n0 = gamma**2/A+h*h*B
        n1 = h*(2*gamma-gamma**2-h*h)/A
        n2 = h*h*((1-2*gamma)/A-B)
        a0 = cap*den0-3*n0/4
        a1 = -3*n1/4
        a2 = cap*den2-3*n2/4
        assert den0 > 0 and a0 > 0
        if h.is_zero():
            assert a1.is_zero() and a2.is_zero()
            gap = a0
        else:
            assert a2 > 0
            gap = a0-a1*a1/(4*a2)
            assert gap > 0
        if h < r:
            assert cap < max_c
            assert cap*heat_ratio < max_c*15/22
        print("PASS inverse cubic, r =", fmt(h), "cap", fmt(cap),
              "quadratic margin >=", fmt(gap))


def support(tau):
    """Enclose the unique minimizer of (tau+z)*log(z)/(2(z-1))."""
    assert 0 < tau < 4

    def T(z):
        return (z-1-z.log())/(z.log()+1/z-1)

    if tau < 1:
        lo, hi = one/1024, 1023*one/1024
    else:
        lo, hi = 1025*one/1024, R(1024)
    assert T(lo) < tau < T(hi)
    for _ in range(80):
        mid = (lo+hi)/2
        if T(mid) < tau:
            lo = mid
        else:
            assert tau < T(mid)
            hi = mid
    z = lo.union(hi)
    return (tau+z)*z.log()/(2*(z-1))


def budget(name, lines, lam, cap):
    # For r0 >= 0 the slope is r0^4. Every resulting affine
    # majorant is valid on the full positive half-line.
    opts = []
    for i in range(161):
        a = R(i)/160
        B = a**4
        c = R(0)
        for u, v in lines:
            c = c.max(u-4*a*(v/3)**(3*one/4))
        opts.append((B, c))
    mesh = 8192
    drift, chi = R(".4"), R(".353")
    theta = 2*chi/(3*(drift+chi))
    total = R(0)
    for i in range(1, mesh+1):
        x = R(i)/mesh
        upper = opts[0][1]
        if i < mesh:
            b = (drift+chi)*15*mesh/(22*(mesh-i))
            gain = (((1+b)**(1+theta)-1)/((1+theta)*b))**3
            for B, a in opts[1:]:
                upper = upper.min(a+B*gain)
        total += x**(lam-1)*upper/mesh
    assert total < cap, (name, total, cap)
    print("PASS", name, "heat budget", fmt(total),
          "<", fmt(cap), "using", len(opts), "slopes x", mesh, "cells")


def backward():
    q0, w = R(".941"), R(".1")
    nu, eta, lam = R("1.475"), R(".028"), R("2.7")
    for x, u, v in [(q0, R(".94101"), R(".944")),
                    (q0+w, R("1.31101"), R("1.470"))]:
        tau = 2 - (nu + (1-x)**2/eta)/x
        bound = 2*x*support(tau)
        assert p*x+lam*(x-q0) < u and bound > v
        print("PASS q =", fmt(x), "cross support", fmt(bound), ">", fmt(v))
    assert 2*support(R(2)) > R("2.7")
    budget("moderate", [(R(".94101"), R(".944")),
                        (R("1.31101"), R("1.470"))], lam, R(".0995"))
    budget("high", [(R("2.5"), R("2.7"))], R(4), R(".159"))
    assert R("1.6")/4 + R(".20") < R(".61")
    assert p+(p+4)*R(".61") < R("4.1")
    assert p+(p+4)*R(".1") < R("1.6")
    assert (2-R("1.99"))*500 > R("4.1")
    assert R("1.99")/R(".1")**2+one/R(".002") < 700


def powers():
    for a, C, slope in [(-R(".9"), R(".242"), one/5),
                        (q, 3*one/4, one/2)]:
        m = C-abs(a)*r/2
        M = C+abs(a)*r/2
        g = 1-C-abs(a-2)*r/2
        assert g > 0 and m > 0
        lap = ((1-m)*slope**2).max(4*slope*(M-1))
        cost = M+lap+a*(a-1)*r*r*slope**2/(4*g)
        if a < 0:
            base = 4*(one+a/3)**(-4)*slope.exp()/(1-2*(slope*a/3)**2)
            trace = (D*cost).exp()*base/m
            norm = ((12*pi*pi)**(one/2))*(15*one/2)**2
            assert norm < 613 and trace < 14000
            small = (trace*(2*norm)**(-a))**(one/(1-a))
            assert small < 5000 and (14000*(2*R(613))**(-a))**(1/(1-a)) < 5000
            print("PASS inverse power, normalized trace", fmt(trace),
                  "small-charge prefactor", fmt(small))
        else:
            base = 4**q*(3+1/(1-one/(2*q)))
            trace = ((D*cost).exp()*base/m)**(1/q)
            assert trace < 250
            X = 3*one/8
            weights = X.exp()*(1+2/((X/2).exp()-1))**4
            assert weights < 4*10**4
            cover = (1/q).exp()*250*R(32).sqrt()*4*16**(p/2)*200
            assert cover < 10**7
            print("PASS positive power, smoothing", fmt(trace),
                  "mixed estimate", fmt(cover))


def response_cost():
    # epsilon=Y^(1/3)/5, heat kernel on a scaled [1/2,1] box.
    cap = R("8.2")/5+R("4.1")*25/(4*pi)**2
    assert cap < R("2.3")
    volume = R(".16").exp()*(8*pi*K)**2*8*(4*one/3)
    assert cap**3*volume < 10**6
    event = 10**4*(1000*(-transition).exp())**(9*one/19)
    # B6^2/B2^2 <= exp(74).
    loss = 700*2**p*(10**6*event)**(2*one/3)*R(74).exp()
    assert loss < R("3.36e-7") < R("1e-6")
    print("PASS high-strength exceptional cost", fmt(loss))


def tilt_and_source():
    # s < 1/1000 in absolute resampling. d = distance to the cube centre.
    assert 1/(4*pi*pi*(one/16-one/1000)) < 1
    # (d-1)_+²/(4K) >= d²/14 + d²/200 - 1.8
    gap = 1/(4*K)-one/14-one/200
    assert gap > 0 and 1/((4*K)**2*gap)-1/(4*K) < R("1.8")
    assert 4*R("1.8").exp()*(200*pi)**2 < 10**7
    assert 8*10**7+5000 < 10**9
    assert one/14-2*one/35 > one/74
    assert 9*one/(19*35) > one/74 and R(10**9)**(one/8) < 20
    # The untilted adjoint for four environments.
    assert 1/(K+1)+one/2-delta/4 > R(".21")
    assert 3*one/4-(3*one/2)**2/5 >= R(".29")
    assert one/2-one/5 >= R(".29")
    assert ((delta/K)**2+(delta/2)**2).sqrt()+R(2).sqrt() < 3
    assert R(".21")*16**2 > 3*16+1
    # The forward tilt obtains G from F *before* estimating n g.
    assert r*D/(4-D) < R(".55")
    assert R(2).sqrt()/(1-R(".55")) < 4
    assert 17+2*K*R(132*6000).sqrt() < 6000
    assert 16*6000 < 10**5
    # exp(-(j-2)_+^2/16) <= 2 exp(-j^2/24)
    assert R(".5").exp() < 2
    assert 2*R(2).sqrt()*4*16 < 10**6
    assert 2*R(2).sqrt()*2*10**5 < 10**6
    print("PASS absolute resampling and tilted adjoint")


def recurrence():
    assert 36+74*8 < 80*8
    assert R(".45")**2/36 > one/(80*8)
    assert R(".45")+one/21+one/2 < 1
    # On I the previous scale v/8 costs 2*4*8^(p/2).
    assert 2*4*8**(p/2) < 25
    assert 8*sum(2**(p*j) for j in range(4)).sqrt() < 40
    mass = (1+(72*pi).sqrt())**4
    assert mass < 10**5
    gain = 10**6*mass*(25+40+2*20*10**7)
    assert gain < R(50).exp()
    assert R(-10).exp() < one/2
    assert 2 < one.exp()
    print("PASS resampling recurrence, prefactor log", fmt(gain.log()))


def moments():
    # Kato propagation from small cubes. M>=4.
    assert 1/(2*pi*(one/2-one/16).sqrt()) < one/4
    assert ((5*one/4)**2/(36-8*K)).exp() < R("1.2")
    assert R("1.2")*R(2).sqrt()/4 < 1
    V = R(20000)
    assert (1+(36*pi).sqrt())**4 < V
    # M the least power of two >= 10^4 a^3, J=30a.
    a = R(32)
    J = 30*a
    lo = 10**4*a**3
    hi = 2*lo
    assert J*J/(160*a) > 5*a
    assert one+4+3*(-2+4/a+eps) < 0
    obj = 2*a*(61*a)**4*V**(one/32)*lo**(-2+one/8+eps)
    assert obj < R(".14")
    assert 2*a*V.sqrt()*(61*a)**2 < V*lo**2
    # After absorbing, use the upper polynomial C a^7.
    assert 3*eps < 1
    initial = 3*V*hi**(2+eps)
    assert 7/a < 5-2*R(2).log()
    assert initial*R(51-5*32).exp() < 2**(-2*a)
    # On doubling, a^7 grows by 128 while the tail factor is <=2^-64.
    assert initial/(1-128*2**(-2*a)) < R(52).exp()
    assert 52*2*32*one/45 < 74
    assert 52*4*one/15 < 14 and 52*8*one/15 < 28
    print("PASS moment recursion, diagonal", fmt(obj),
          "initial log", fmt(initial.log()))


def projection():
    # Moderate probability, shape of the backward payoff.
    assert 2*(one/(4*K)).exp()*(8*K*pi)**2 < 14000
    assert (16*6)**2*14000 < 10**9
    B = R(".4")+R(".353")
    assert (4*pi)**2*(one/4).exp()*(1+B*D) < 10**3
    assert 2*R(".353") < B
    # Integral of |h|^(6/5), interpolate to 1/8, then take root 8.
    assert (R(10)**(R("6.6")*5/48)*R(".04").exp())**(one/8) < 2
    assert (1+(800*pi).sqrt())**2 < 3000
    assert 1/(1-2**(-one/128+eps/2)) < 200
    assert (1+2**(1-1/q+eps/2)) < 4
    # One direction for both halves of the propagation.
    c = R("3.23")
    assert r*D/(c-D) < 11*one/12
    assert K/(1-one/32) < c and 12*21**2 < 6000
    C = 6000*2*3000*4*10**7*200*R(14).exp()*2**(p/2)
    assert C < R(55).exp()
    modloss = (R(".99")*77-1)**2/(4*c)-transition-55
    assert modloss > 20
    large = (440/R(2).sqrt()-1)**2/640
    assert large > 60 and large-51-28-p*R(2).log()/2 > 20
    print("PASS moderate exterior log margin", fmt(modloss),
          "high exterior log margin", fmt(large-51-28-p*R(2).log()/2))
    # The principal projection and the sum of the increments.
    tiny = 4*R(-20).exp()/(1-4*R(-60).exp())
    assert R("1.001")*(one-R(".0005"))**(-2) < R("1.01")
    assert 1001*(one-R(".0005"))**(-2)*tiny**2 < R("1e-8")


def matching():
    # Lower deficit of exponential near zero. Upper tail and zeta(2).
    assert 1-one/4+one/18-one/96 > R(".795")
    tail = R(-16).exp()/16
    for j in range(32,512):
        a, b = R(j)/32, R(j+1)/32
        tail += ((-a).exp()-(-b).exp())/a
    assert tail < R(".224")
    assert sum(one/(i*i) for i in range(1,21))+one/20 < R("1.65")


def compare(name, nu, eta, V, E, h, L):
    nu, eta, V, E, h = map(R, (nu, eta, V, E, h))
    k = (1+(2*delta-E*delta**2)/V).sqrt()
    alpha = (p*(1+delta/V)/k-1)/2
    z = 2*k*h
    log = (1+1/z).log()
    bound = log-R(".795")+z*log+R(".224")+R("1.65")*alpha/(1-alpha)
    gap = 1/alpha-1/(1-eps/2)-bound
    assert 0 < h < R(".001") and k > 1 and 0 < alpha < 1
    assert gap > R(".01")
    assert k*(2-eps)-eps-p*delta/V-(k*k-1)*h > 2
    cost = V*h*h*L**4/64
    tiny = R("1e-6")+cost*R("1e-8")
    am = nu-V-R("1.01")*cost-8*tiny
    pm = E-eta-2*tiny
    if name == "moderate":
        assert gap > R(".011")
        assert cost < R(".058144") and am > R(".00626")
        assert pm > R(".000297")
    else:
        assert gap > R(".046")
        assert cost < R(".039346") and am > R(".02025")
        assert pm > R(".000997")
    print("PASS", name, "match", fmt(gap), "spectral cost", fmt(cost),
          "A and P margins", fmt(am), fmt(pm))


if __name__ == "__main__":
    algebra()
    scalar_profile()
    backward()
    powers()
    response_cost()
    tilt_and_source()
    recurrence()
    moments()
    projection()
    matching()
    compare("moderate", "1.475", ".028", "1.41", ".0283", ".000274", 77)
    compare("high", "1.99", ".002", "1.93", ".003", ".0000059", 440)
    print("PASS scalar checks: 1 <= K <= 25/8")
