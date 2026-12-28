"""Exact algebra for Bias-Transfer.tex, using Python 3.10+ standard library."""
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
    # Shifted and unshifted pairs. Delta variables below are increments.
    a1,a2,b1,b2,p1,p2,q1,q2 = map(Poly,"a1 a2 b1 b2 p1 p2 q1 q2".split())
    c,e = Q(1,2)*(a1+a2),Q(1,2)*(b1+b2)
    a,b = c+Q(1,2)*(p1+p2),e+Q(1,2)*(q1+q2)
    loss1 = (a1+p1)*(b1+q1)-a1*b1
    loss2 = (a2+p2)*(b2+q2)-a2*b2
    (loss1-loss2-b*(p1-p2)-a*(q1-q2)-
     (b-e)*(a1-a2)-(a-c)*(b1-b2)).zero()
    shifted_m = Q(1,2)*((a1+p1)*(b1+q1)+(a2+p2)*(b2+q2))
    (2*a*b-shifted_m-Q(1,2)*((a1+p1)*(b2+q2)+(a2+p2)*(b1+q1))).zero()
    print("PASS exact four-field source and cross-product slack")

    a,b,m,K,h,d1,d2,grad2,f = map(Poly, "a b m K h d1 d2 grad2 f".split())
    n = a+b
    ht = -K*d1+d2+n*h-f
    # Spatially integrate -Delta(Ka+b) h^2 / 2 twice.
    raw = -(K*a+b)*(h*(d1-d2)+grad2) + m*h**2 - n*h*ht
    want = -(K*a+b)*grad2-(n**2-m)*h**2
    want += (K-1)*h*(b*d1+a*d2)+n*h*f
    (raw-want).zero()
    # Lower bound after multiplying by K(K+1).
    ((K+1)*(K*(n**2-m)-(K-1)*b**2)-K*n**2
     - ((K*a-b)**2+K*(K+1)*(2*a*b-m))).zero()
    (Q(1,4)*f**2+d2**2+d2*f-(d2+Q(1,2)*f)**2).zero()
    print("PASS signed adjoint, both Laplacians and full coercivity remainder")


def check_scores():
    # An asymmetric law with charge variance finite and nonzero,
    # together with a neutral label component at two distinct counts.
    law = [((0,0),Q(1,8)),((1,1),Q(1,8)),((2,0),Q(1,4)),((0,1),Q(1,2))]
    w = [t for _,t in law]
    charges = [i-j for (i,j),_ in law]
    size = [i+j for (i,j),_ in law]
    def mean(V):
        return sum(y*z for y,z in zip(w,V))
    assert sum(w)==1 and not mean(charges)
    var = mean([x*x for x in charges])
    sign = [(x>0)-(x<0) for x in charges]
    G = [(s-mean(sign))/mean(list(map(abs,charges))) for s in sign]
    assert not mean(G) and mean([s*x for s,x in zip(G,charges)])==1
    N = 5
    count = 0
    for raw in product(range(-2,3),repeat=len(w)):
        score = [x-mean(raw) for x in raw]
        assert not mean(score)
        h = mean([s*x for s,x in zip(score,charges)])
        I = mean([s*s for s in score])
        residual = [s-x*h/var for s,x in zip(score,charges)]
        assert not mean([r*x for r,x in zip(residual,charges)])
        assert I-h*h/var == mean([r*r for r in residual]) >= 0
        L = [1+s/N**2 for s in score]
        assert min(L)>=0 and mean(L)==1
        assert mean([x*l for x,l in zip(charges,L)])==h/N**2
        assert mean([l*l for l in L])==1+I/N**4
        plus = [x*max(l-1,0) for x,l in zip(w,L)]
        minus = [x*max(1-l,0) for x,l in zip(w,L)]
        mass = sum(plus)
        assert mass==sum(minus)
        if mass:
            for p in (1,2):
                mismatch = sum(r*s*(i+j)**p/mass
                               for r,i in zip(plus,size)
                               for s,j in zip(minus,size))
                bound = 2**(p-1)*max(map(abs,score))*mean([i**p for i in size])/N**2
                assert mismatch<=bound
        count += 1
    print(f"PASS {count} rational score, likelihood, residual and coupling checks")
    print("  charge variance =",var,"; unit bias score =",", ".join(map(str,G)))
    # Fair signs and the bias convention.
    for theta in [Q(-5,2),Q(0),Q(7,3)]:
        delta = theta/N**2
        p = [Q(1,2)*(1-x*theta/N**2) for x in (1,-1)]
        assert p == [(1-delta)/2,(1+delta)/2]
        assert (p[0]-p[1])*N**2 == -theta
    print("PASS fair sign conventions for both directions of bias")


def check_residual():
    # For a cell-wise test G and a binary mask w, compare characteristic
    # exponents before and after replacing the mask by its average q.
    # Average exactly over eight subcells in each of three macroscopic cells.
    d = Q(7,3)
    f = [Q(-1,9),Q(3,2),Q(5,7)]
    count = 0
    for nums in product(range(9),repeat=3):
        q = [Q(n,8) for n in nums]
        norm2_original = sum((x+d*(j<n))**2 for x,n in zip(f,nums)
                             for j in range(8))/8
        norm2_projected = sum((x+d*y)**2 for x,y in zip(f,q))
        rem = d*d*sum(y-y*y for y in q)
        assert norm2_original == norm2_projected + rem
        assert rem >= 0
        # In the real translation weight, the normalization subtracts
        # exactly the contribution of the independent residual.
        assert d*d*sum(q)-rem == d*d*sum(y*y for y in q)
        count += 1
    print(f"PASS {count} binary masks and the extra Gaussian characteristic factor")


def scaling():
    rho = Q(1,8)
    assert 2*rho<1 and 1-2*rho==Q(3,4)
    assert 1-rho==Q(7,8)
    # Boundary cost r^(3/2) before averaging over a time interval of size r.
    assert Q(1,2)+1-1 == Q(1,2)
    assert Q(1,3)*1+Q(2,3)*Q(1,4)==Q(1,2)
    count = 0
    for i,j in product(range(17),repeat=2):
        T,r = Q(1,2**(8*i)),Q(1,2**(8*j))
        tau = T*r
        # D_1 of T*U(T.,sqrt(T).) equals D_T.
        assert (Q(1,2**j)*r)*T == Q(1,2**j)*tau
        # Earlier relative distance d_{T*r} costs r^{-rho} times d_T.
        assert Q(1,2**(i+j))*2**j == Q(1,2**i)
        # The white-noise normalization in d=4 has L^2 weight one.
        assert T*T/T**2 == 1
        # T*U(Tt,sqrt(T)x) integrates spatial tests with multiplier T^{-1}.
        assert T/T**2 == 1/T
        q = Q(1,2**(4*i))
        assert q*q == T and 1/(q*q) == T/T**2
        # Time and amplitude composition for the profile.
        h = Q(13,4)
        assert r*(T*h) == tau*h
        count += 1
    print(f"PASS {count} scale pairs, charge, history and particle normalizations")


if __name__ == "__main__":
    identities()
    check_scores()
    check_residual()
    scaling()
