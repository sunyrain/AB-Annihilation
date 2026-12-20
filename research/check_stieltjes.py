"""Rational identities, Bernstein bounds and Gauss sums for Stieltjes-Strength."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

from flint import arb, ctx


def cubics(s, r, x, y):
    c, p = x+y, x*y
    return (
        (16*s**3*p**2, (1+p)*(4-s*(1+p))),
        (32*r**3*s**3*x**2, (1+x)*(4-r*s*(1+x))),
        (16*s**3*r**2*p**2, (4-s-r*s)*(1+r*c)+s*r*(1+r)*p-r*c*c),
        (16*r**3*s**6*p**2, (4-r-r*s)*(1+c)+r*(1+s)*s*p-s*c*c),
        (32*r**3*s**2*x**6*y**2, (4-r-r*s*x)*(s+1+y)+r*(1+s*x)*p-x*(1+y)**2),
    )


def direct(s, r, x, y):
    t, u = r*x, r*y
    v = 2-s-r
    # diag(s+t,s+u,t+u) plus the covariance of the three differences
    # in one spatial coordinate, divided by 2.
    b, c = 2-s-t-v, v-(2-s-u)
    det = 2*2*2*r+2*v*b*c-2*c*c-2*b*b-2*r*v*v
    assert det == 2*r*((4-r-s)*(s+t+u)+(r+s)*r*x*y-r*(x+y)**2)
    return 64*s*s*t*t*u*u/det**2


def pair(s, t):
    return (4*s*t/((s+t)*(4-s-t)))**2


def charts():
    mesh = [Q(i, 5) for i in range(1, 6)]
    for s, r, x, y in product(mesh, repeat=4):
        values = [a/b**2 for a, b in cubics(s, r, x, y)]
        assert values == [s*pair(s, s*x*y), 2*r*s*pair(r*s, r*s*x),
                          s*direct(s, s*r, x, y),
                          r*s*s*direct(r*s, r, s*x, s*y),
                          2*r*x*x*direct(r*s*x, r, x, x*y)]
    print("PASS  3125 rational substitutions, including the covariance determinant")
    # All denominators have degree <= 2 per variable, directly from cubics().
    for j in range(5):
        a = {i: cubics(*(Q(t, 2) for t in i))[j][1]
             for i in product(range(3), repeat=4)}
        for axis in range(4):
            for i in a:
                if i[axis] == 1:
                    lo = i[:axis]+(0,)+i[axis+1:]
                    hi = i[:axis]+(2,)+i[axis+1:]
                    a[i] = 2*a[i]-(a[lo]+a[hi])/2
        print("  chart", j+1, "Bernstein range", min(a.values()), max(a.values()))
        assert min(a.values()) >= 2 and max(a.values()) <= 12
    rho = Q(7, 4)
    a = (rho+1/rho)/2
    assert 7-5*a*a > Q(1, 4)
    assert 32*((1+a)/2)**6*16 < 1024


def recurrence():
    b = [Q(0), Q(1, 3)]
    for j in range(2, 65):
        b.append(sum(b[i]*b[j-i] for i in range(1, j))/(2*j+1))
    for n in range(1, 65):
        # Check 1-u*cot u by multiplying through by sinc.
        sinc = lambda i: Q((-1)**i, factorial(2*i+1))
        assert sum(sinc(i)*b[n-i] for i in range(n)) == sinc(n)-Q((-1)**n, factorial(2*n))
        df = factorial(2*n)//(2**n*factorial(n))
        trees = comb(2*n-2, n-1)//n
        assert Q(5, 15**n)*factorial(n) <= df*b[n] <= df*trees <= 8**(n-1)*factorial(n)
    # Coefficients of exp(-u w/(8(1-w))) satisfy a first-order differential equation.
    for u in [Q(0), Q(1, 3), Q(1), Q(65), Q(12345, 67)]:
        d = [Q(1)]
        for j in range(1, 40):
            d.append(sum(Q(comb(j-1, k-1), factorial(k))*(-u/8)**k
                         for k in range(1, j+1)))
            assert j*d[j]-2*(j-1)*d[j-1]+max(j-2, 0)*d[j-2] == -u*d[j-1]/8
    print("PASS  64 tree bounds and cotangent coefficients, 195 Borel coefficients")


def solve(A, b):
    rows = [a+[v] for a, v in zip(A, b)]
    for i, row in enumerate(rows):
        assert row[i] > 0
        rows[i] = [u/row[i] for u in row]
        for j, other in enumerate(rows):
            if i != j:
                rows[j] = [v-other[i]*u for v, u in zip(other, rows[i])]
    return [row[-1] for row in rows]


def brackets():
    trials = 0
    for shift in range(1, 8):
        xs = [Q((i+shift)**2, 17) for i in range(9)]
        m = [sum(u**j for u in xs)/len(xs) for j in range(19)]
        for z in [Q(1, 149), Q(1, 5), Q(1), Q(90)]:
            exact = sum(1/(1+z*u) for u in xs)/len(xs)
            lo, hi = 0, 1
            for N in range(1, 10):
                v = []
                for k in (0, 1):
                    H = [[m[i+j+k]+z*m[i+j+k+1] for i in range(N)] for j in range(N)]
                    b = m[k:N+k]
                    v.append(sum(a*w for a, w in zip(b, solve(H, b))))
                assert lo < v[0] <= exact <= 1-z*v[1] < hi
                lo, hi = v[0], 1-z*v[1]
                assert (lo == exact == hi) == (N == 9)
                trials += 1
    print("PASS ", trials, "nested variational brackets on finite test measures")


def integrate(n):
    rule = [((z+1)/2, w/2) for z, w in
            (arb.legendre_p_root(n, j, weight=True) for j in range(n))]
    assert sum(w for _, w in rule).contains(1)
    # Sum the first two charts, each in three variables.
    cross = arb(0)
    for (s, ws), (x, wx), (y, wy) in product(rule, repeat=3):
        p = x*y
        cross += ws*wx*wy*16*s**3*(p**2/((1+p)*(4-s*(1+p)))**2
                              + 2*y**3*x**2/((1+x)*(4-y*s*(1+x)))**2)
    # Integrate the three remaining charts together. Hoist common xy factors.
    tri = arb(0)
    for (x, wx), (y, wy) in product(rule, repeat=2):
        c, p = x+y, x*y
        k = x*(1+y)**2
        for s, ws in rule:
            sx = s*x
            a, b = (1+s)*s*p, (1+sx)*p
            t, u = 1+c, s+1+y
            w = ws*wx*wy*16*s**2*p**2
            m, v = s**4, 2*x**4
            h = s*c*c
            for r, wr in rule:
                d1 = (4-s-r*s)*(1+r*c)+s*r*(1+r)*p-r*c*c
                d2 = (4-r*(1+s))*t+r*a-h
                d3 = (4-r*(1+sx))*u+r*b-k
                tri += w*wr*r**2*(s/d1**2+r*(m/d2**2+v/d3**2))
    err = 4096*(arb(4)/7)**(2*n)/(1-arb(4)/7)
    print("Gauss order", n, "per-axis analytic error <=", err)
    cross += arb(0, 6*err)
    tri += arb(0, 12*err)
    m1 = (504*arb(3).log()-768*arb(2).log())/5-3
    m2 = 2*(m1+4*cross+8*tri)
    print("m1 =", m1)
    print("integrated cross pair, triangle =", cross, tri)
    print("m2 =", m2, "variance =", m2-m1**2)
    assert arb("1.27271176373785") < m1 < arb("1.27271176373786")
    assert abs(cross-arb("0.053507391950")) < arb("1e-12")
    assert abs(tri-arb("0.016795611854")) < arb("1e-12")
    assert arb("3.2422124526") < m2 < arb("3.2422124528")
    assert m2-m1**2 > arb("1.62")
    print("PASS  Three expansion coefficients and variance")
    for z in (arb(1)/10, arb(1), arb(10)):
        lo = 1+z/(1+z*m1)
        hi = 1+z-z**2*m1**2/(m1+z*m2)
        print("z =", z, "bracket:", lo, hi)
        assert 1 < lo < hi < 1+z


if __name__ == "__main__":
    ctx.prec = 104
    assert 2*arb(2).sqrt()/3+arb(59)/25/(3*arb(3).sqrt())*40/27 < arb(5)/3
    assert arb(3)/25*(-arb(3)/50).exp()/(2*arb.pi()).sqrt() > arb(1)/25
    print("PASS  Conditional lower bound constants")
    charts()
    recurrence()
    brackets()
    integrate(36)
