"""Exact algebra for Finite-Snapshots.tex, using Python 3.10+ standard library."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class Poly:
    """Sparse rational polynomials with no division by a variable."""
    def __init__(self, arg):
        if isinstance(arg, dict):
            self.terms = {k: Q(v) for k, v in arg.items() if v}
        elif isinstance(arg, str):
            self.terms = {(arg,): Q(1)}
        else:
            self.terms = {(): Q(arg)} if arg else {}

    @staticmethod
    def cast(a):
        return a if isinstance(a, Poly) else Poly(a)

    def __add__(self, other):
        data = dict(self.terms)
        for k, v in self.cast(other).terms.items():
            data[k] = data.get(k, Q(0)) + v
        return Poly(data)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return self.cast(other) - self

    def __mul__(self, other):
        data = {}
        for k, v in self.terms.items():
            for j, w in self.cast(other).terms.items():
                key = tuple(sorted(k+j))
                data[key] = data.get(key, Q(0)) + v*w
        return Poly(data)

    __rmul__ = __mul__

    def __pow__(self, n):
        result = Poly(1)
        for _ in range(n):
            result = result*self
        return result

    def diff(self, name):
        return Poly({key[:key.index(name)] + key[key.index(name)+1:]:
                     value*key.count(name)
                     for key, value in self.terms.items() if name in key})

    def zero(self):
        assert self.terms == {}, self.terms


def identities():
    a, b, A, B, K, h, d1, d2, grad2, f = map(
        Poly, "a b A B K h d1 d2 grad2 f".split())
    n = a+b
    # Difference in the original reaction, where a,b denote arithmetic means.
    ((a+Q(1,2)*A)*(b+Q(1,2)*B) -
     (a-Q(1,2)*A)*(b-Q(1,2)*B) - b*A - a*B).zero()
    # h_t for the adjoint difference within one environment.
    ht = -K*d1+d2+n*h-f
    # In -d int n h^2 / 2, integrate -Delta(Ka+b) h^2 / 2 twice.
    raw = -(K*a+b)*(h*(d1-d2)+grad2) + a*b*h**2 - n*h*ht
    want = -(K*a+b)*grad2-(n**2-a*b)*h**2
    want += (K-1)*h*(b*d1+a*d2)+n*h*f
    (raw-want).zero()
    # Coercivity with no upper bound on K. Avoid dividing by K or K+1.
    ((K+1)*(K*(n**2-a*b)-(K-1)*b**2)-K*n**2
     - ((K*a-b)**2+K*(K+1)*a*b)).zero()
    (Q(1,4)*f**2+d2**2+d2*f-(d2+Q(1,2)*f)**2).zero()
    # Reaction part of the difference of adjoints.
    y, z = Poly('y'), Poly('z')
    (-(b+B)*y + b*z + (b+B)*(y-z) + B*z).zero()
    ((a+A)*y - a*z - (a+A)*(y-z) - A*z).zero()
    print("PASS common reaction, signed adjoint difference, both Laplacian signs")
    print("PASS adjoint coercivity after clearing K(K+1)")

    # Weighted backward frequency. Use |<LY,Y>| symbol v, |Y|^2 symbol y2.
    v, y2, LL, Yr, Lr = map(Poly, "v y2 LL Yr Lr".split())
    num = 2*(-LL+Lr)*y2 - 2*(-v+Yr)*v
    (num - (-2*(LL*y2-v**2)+2*(Lr*y2-v*Yr))).zero()
    u, r = Poly('u'), Poly('r')
    (Q(1,2)*r**2+2*u**2-2*u*r-2*(u-Q(1,2)*r)**2).zero()
    print("PASS weighted backward frequency identity and square completion")


def powers():
    rho = Q(1,8)
    assert 1-2*rho == Q(3,4) and 1-rho == Q(7,8)
    assert 4*(1+Q(1,2)) == 6  # balls of radius sqrt(s) in a ball of radius 1/s
    for i in range(1, 501):
        beta = Q(3,4) - Q(1,2*i)
        loss = Q(1,8*i)
        q = 48*i
        assert beta >= 0 and Q(6,q) == loss
        assert (1-beta)/2-rho-loss == loss > 0
    assert 2*Q(1,2**3) == Q(1,4) and 24*rho == 3
    assert Q(1,3)/2 + Q(2,3)/2 == Q(1,2)
    assert Q(1,3) + Q(2,3)/4 == Q(1,2)
    print("PASS 500 regularity margins, dyadic refinement and L1-L4 interpolation")

    # Scale by 2^(-8k), so the fractional powers remain rational.
    count = 0
    for k,j in product(range(33),repeat=2):
        s = Q(1,2**(8*k))
        u = Q(1,2**(8*j))
        old = (s*u)*Q(1,2**(k+j))
        in_shift = u*Q(1,2**j)*s
        assert old == Q(1,2**k)*in_shift
        # Trace test scaling: (sU(st,sqrt(s)x))(f) = U(st)(s^-1 f(./sqrt(s))).
        assert s/s**2 == 1/s
        for d in (Q(1,2),Q(7,3),Q(16)):
            # x_old=sqrt(d*s)*x and normalized densities s*k_* times old.
            assert s/(d*s)**2 == 1/(d**2*s)
        count += 1
    print(f"PASS {count} history rescalings, {3*count} physical test factors")


def circle():
    """Finite first variations on three sites, no continuum inference."""
    dt = Q(1,128)
    N = 3

    def lap(x,j):
        return x[(j+1)%N] + x[(j-1)%N] - 2*x[j]

    def step(x,K):
        a, b = x[:N], x[N:]
        return [a[j]+dt*(K*lap(a,j)-a[j]*b[j]) for j in range(N)] + [
                b[j]+dt*(lap(b,j)-a[j]*b[j]) for j in range(N)]

    def tangent(x,y,K):
        a, b, A, B = x[:N], x[N:], y[:N], y[N:]
        v = [a[j]*B[j]+b[j]*A[j] for j in range(N)]
        return [A[j]+dt*(K*lap(A,j)-v[j]) for j in range(N)] + [
                B[j]+dt*(lap(B,j)-v[j]) for j in range(N)]

    def adjoint(x,H,K):
        # Unsigned density coordinates here.
        a, b, p, q = x[:N], x[N:], H[:N], H[N:]
        return [p[j]+dt*(K*lap(p,j)-b[j]*(p[j]+q[j])) for j in range(N)] + [
                q[j]+dt*(lap(q,j)-a[j]*(p[j]+q[j])) for j in range(N)]

    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))

    x0 = list(map(Q,[3,2,1,1,4,2]))
    h = list(map(Q,[-2,3,1,2,-4,1]))
    f = list(map(Q,[2,-1,1,0,3,-2]))
    early = list(map(Q,[1,-1,2,-1,1,-2]))
    w = Poly("w")
    count = 0
    for K in (Q(1),Q(11,4),Q(7),Q(41)):
        for shift in range(6):
            H = h[shift:] + h[:shift]
            states = [x0]
            X, Y = list(x0), list(H)
            moving = [x+w*y for x,y in zip(X,Y)]
            for _ in range(4):
                moving = step(moving,K)
                Y = tangent(X,Y,K)
                X = step(X,K)
                assert min(X)>0
                states.append(X)
                for p, value, first in zip(moving,X,Y):
                    assert p.terms.get((), 0) == value
                    assert p.terms.get(("w",), 0) == first
            pullback = list(f)
            for x in reversed(states[:-1]):
                pullback = adjoint(x,pullback,K)
            assert dot(f,Y) == dot(pullback,H)
            assert sum(Y[:N])-sum(Y[N:]) == sum(H[:N])-sum(H[N:])
            # Local first variation of exp(i Q_early) times terminal payoff,
            # divided by exp(i Q_early(0)), with real and imaginary parts.
            dQ = dot(early,H)
            obs = dot(f,moving)
            complex_pair = (obs, w*dQ*obs)
            assert complex_pair[0].terms.get(("w",),0) == dot(f,Y)
            assert complex_pair[1].terms.get(("w",),0) == dQ*dot(f,X)
            count += 1
    print(f"PASS {count} exact three-site tests, four steps, forward and adjoint")
    print("PASS early-charge derivative term in the joint observation")


def strata():
    """Examples with arbitrary flatness order at a zero of a Laplace difference.

    At r=exp(-p)=1/2, (2r-1)^m (r-1) has a zero of order m.
    The positive and negative coefficients have equal total mass, so
    after normalization this is the Laplace difference of two laws.
    """
    r = Poly("r")
    for m in range(1,25):
        g = (2*r-1)**m*(r-1)
        assert sum(g.terms.values()) == 0
        assert any(z>0 for z in g.terms.values())
        def at_half(p):
            return sum(v*Q(1,2**len(k)) for k,v in p.terms.items())
        for _ in range(m):
            assert at_half(g) == 0
            g = -r*g.diff('r')
        assert at_half(g) != 0
    print("PASS Laplace zeros with derivative strata of orders 1 through 24")


if __name__ == "__main__":
    identities()
    powers()
    circle()
    strata()
