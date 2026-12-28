"""Exact algebra for Sharp-Energy.tex, using Python 3.10+ standard library."""
from fractions import Fraction as Q
from math import factorial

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


def identity():
    d, w, t, ell, a, p, v = map(Poly, ('d','w','t','ell','a','p','v'))
    K, b = d+1, a-p
    # v = time derivative of the fast field a. Clear d*w^2.
    def dt(F):
        return F.diff('t') + v*F.diff('a') - w*(p+d*a)*F.diff('p')
    R = t*(v+K*w*a)+a+b
    defect = t*(v+K*w*a)-ell*a
    E = t*d*w*((1+ell)*a**2+b**2)+2*t*w*p**2+p**2
    cost = (d*w*(2-ell-ell**2)*a**2 +
            t*d*w**2*(2*K*(1+ell)+2)*a**2 + 2*(K+1)*t*w**2*p**2)
    (d*w*(R**2-defect**2) - dt(E) - cost).zero()
    ((R-defect) - ((1+ell)*a+b)).zero()
    # Same placeholders a,v are used for the mean m and m'.
    (t*((t*v+2*a)**2-(t*v+a)**2-a**2) - dt(t**2*a**2)).zero()
    c, e, m, mp = map(Poly, ('c','e','m','mp'))
    # ell*A - t*L_K A when L_K A = -e*A-c*B, B=A-P.
    (ell*(a-m)+t*(e*a+c*b+mp)
     - ((ell+t*(c+e))*a - t*c*p - (ell*m-t*mp))).zero()
    print("PASS polynomial identity for arbitrary K, ell, t and positive frequency")
    print("PASS mean identity, polarization and centered reaction")


def integral(f, g, extra):
    """Integral x^extra f(x)g(x) dx, terms are (coefficient,power,rate)."""
    return sum(Q(a*b*factorial(j+k+extra), (r+s)**(j+k+extra+1))
               for a,j,r in f for b,k,s in g)


def example():
    # K=2, ell=1. The radial measure at t=1 is x dx/(16*pi^2).
    A = [(1,1,2)]
    B = [(1,0,1),(-1,0,2)]
    P = A+[(-a,j,r) for a,j,r in B]
    R = A+A+B
    I_A = integral(A,A,1)
    I_P = integral(P,P,1)
    I_R = integral(R,R,0)
    assert I_R == 10*I_A + 6*I_P and I_A>0 and I_P>0
    assert integral(A,P,1)<0
    assert integral(A,P,1)**2 < I_A*I_P
    print("K=2, ell=1, t=1, after multiplication by 16*pi^2")
    print("  A squared:", I_A, " P squared:", I_P)
    print("  residual squared in order -1:", I_R)
    print("  cross moment A,P:", integral(A,P,1))
    print("PASS simultaneous equality and negative cross moment")


def exponents():
    rho, larger = Q(1,8), Q(3,16)
    # Section 8. At ell >= 1-rho the only possible even covariance degree is 4.
    low, high = 4*(1-2*rho), 4*(1+rho)
    assert 2 < low <= 4 <= high < 6 and 8*rho < 2
    # Section 10. k-1 > 4+2*k*rho follows from k >= 7 by the positive slope.
    slope = 1-2*rho
    assert slope > 0 and 7*slope > 5
    # Section 17. Weight growth plus residue-class cost and single-block cost.
    for r in (rho,larger):
        assert 2*r + 4*Q(1,8) - 1 < 0 and r < 1
    # Sections 24-26. d <= 4(ell+rho), hence tau >= -rho and rho'+tau > 0.
    assert larger > rho and 1-rho>0
    print("PASS covariance degree interval at ell >= 7/8:",low,"to",high)
    print("PASS high cumulant degree obstruction from k=7")
    print("PASS absorption powers:", *(2*r-Q(1,2) for r in (rho,larger)))
    print("PASS second rescaling tail power margin:",2*(larger-rho))


if __name__ == "__main__":
    identity()
    example()
    exponents()
