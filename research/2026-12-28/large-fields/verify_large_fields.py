"""Finite identities and sanity checks for Large-Fields.tex (Python 3.10+).

The polynomial checks use rational arithmetic. Quadrature only tests numerical
normalizations. Neither checks PDE estimates nor the underlying particle inputs.
"""
from fractions import Fraction as Q
from itertools import product
from math import erfc, exp, pi, sqrt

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


def entropy():
    a,b,c,d,K,z,l,r = map(Poly, "abcdKzlr")
    A,B = a-c,b-d
    C,E = z*a+(1-z)*c, z*b+(1-z)*d
    (z*a*b+(1-z)*c*d-C*E-z*(1-z)*A*B).zero()
    ((z*l+(1-z)*r)**2-z*l**2-(1-z)*r**2+z*(1-z)*(l-r)**2).zero()
    (4*((a**2+c**2)*Q(1,2)-a*c)-2*(a-c)**2).zero()
    P,F = A-B,K*A-B
    (P*F+(K+1)*A*B-K*A**2-B**2).zero()
    # Same-sign gains a,c >= 0 over old values b,d; common loss minus 2ac.
    ((2*d+c)*a+(2*b+a)*c-2*a*c-2*(a*d+b*c)).zero()
    print("PASS exact: mixed reaction, log Hessian, Hellinger, entropy and Kato loss")


def positive(x):
    return max(x,0)


def overlap():
    count = 0
    for ap,bp,a,b,u,L in product(range(4),range(4),range(4),range(4),
                                  range(-4,5),(1,2,7)):
        A,B = Q(ap-a,L), Q(bp-b,L)
        R,S = A-positive(u),B-positive(-u)
        assert positive(R*S) <= positive(A*B)+Q(a*positive(-u)+b*positive(u),L)
        if A*B>0:
            assert (bp+b)*abs(A)+(ap+a)*abs(B) >= 2*L*A*B
        count += 1
    print("PASS finite grid: signed overlap and Kato terms,",count,"cases")


def exponents():
    err = -Q(1,4)
    r = -Q(1,32)
    short = -2+1
    assert err-3*r == -Q(5,32)
    assert short < err-3*r < r < r/2 == -Q(1,64)
    # For 0 < alpha < 1 every inequality below is affine in chi=alpha/512.
    for chi in (Q(0),Q(1,512)):
        eta = 8*chi
        assert 2-2*chi >= 2-3*chi > Q(3,2)
        assert eta >= 3*chi and eta < Q(5,32)
        ell = (1-chi)/4
        assert chi/2+2*ell-Q(1,2) == 0
        assert 2*ell-Q(1,2) == 1-chi-2*ell-Q(1,2) == -chi/2
        assert -chi+chi/2 == -chi/2
        assert 0 < ell < Q(1,2)
    # Strict for chi > 0 in first comparison and bridge errors.
    tail_exponent = 1+8*(1-Q(5,4))
    assert tail_exponent == -1
    r0,D = map(Poly,('r0','D'))
    # Check dyadic Abel summation with the exact terminal correction.
    x = [Poly('D'+str(j)) for j in range(9)]
    left = sum(r0**j*(v-(x[j-1] if j else D)) for j,v in enumerate(x))
    right = (1-r0)*sum(r0**j*v for j,v in enumerate(x))-D+r0**len(x)*x[-1]
    (left-right).zero()
    print("PASS exact: local, separation, outer-path, bridge and dyadic exponents")
    print("PASS exact: geometric averaging, including the terminal correction")


def normalizations():
    # In four dimensions the squared kernel has integral
    # (4*pi*s)^(-4)*(2*pi*s)^2.  Strip off (pi*s)^(-2).
    norm = Q(2**2,4**4)
    assert norm == Q(1,8**2)
    assert 1/(2*norm)==32
    D,d,k,t,w = map(Poly,"Ddktw")
    # Use D_physical=dD and sqrt(v)=dw, so sigma=kw in normalized units.
    num_norm,den_norm = 32*D**2*t**2*k**2,(k*w)**2
    num_phys,den_phys = 32*(d*D)**2*t**2,(d*w)**2
    (num_norm*den_phys-num_phys*den_norm).zero()
    # Verify the minimizing two-site weight by completing the square.
    w,rho = map(Poly,('w','rho'))
    (w**2+(1-w)**2+2*w*(1-w)*rho-Q(1,2)*(1+rho)
     -2*(1-rho)*(w-Q(1,2))**2).zero()
    # With p^2=g and s^2=Dprime, multiply the speed gap by 4 Dprime.
    speed,p,s = map(Poly,('speed','p','s'))
    (speed**2+4*s**2*p**2-4*s*p*speed-(speed-2*s*p)**2).zero()
    print("PASS exact: heat norm, physical scale, two-site cost and speed minimum")
    # Direct quadrature of sqrt(k*g/Dprime), separately from the closed form.
    cases = ((1.,1.,1.,1.,1.,0.),(3.,2.,0.75,1.5,2.,0.),
             (0.5,3.,1.2,0.5,0.25,1.),(1.,8.,3.,0.125,1.,2.))
    n = 8192
    for D,Dp,k,t0,t,r in cases:
        s = D*(t+t0)
        def heat(a,x):
            return exp(-x*x/(4*a))/(4*pi*a)**2
        def f(x):
            return sqrt(k*heat(s,x)/heat(2*D*t0,0.)/Dp)
        end = r+10*sqrt(8*s)
        h = (end-r)/n
        val = h/3*(f(r)+f(end)+sum((2 if j%2==0 else 4)*f(r+j*h)
                                    for j in range(1,n)))
        exact = 2*t0/(t+t0)*sqrt(2*pi*s*k/Dp)*erfc(r/sqrt(8*s))
        assert abs(val-exact)<1e-10*max(1.,exact)
        if t==t0 and r==0:
            assert abs(val-2*sqrt(pi*k*D*t0/Dp))<1e-10
    print("PASS numerical: radial action and erfc formula,",len(cases),"cases")


if __name__ == "__main__":
    entropy()
    overlap()
    exponents()
    normalizations()
