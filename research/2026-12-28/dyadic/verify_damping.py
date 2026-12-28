"""Finite exact checks for Dyadic-Damping.tex with Python 3.10+.

Rational identities and exhaustive finite tests only.  The probability and
PDE assertions in the paper require independent mathematical review.
"""
from fractions import Fraction as Q
from math import factorial, comb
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


def scaling():
    # Four-dimensional exponents in r for h_*=r h(z+sqrt(r)y),
    # its squared norm, k_r=r^(-1) exp(-|y-z|^2/(C r)), and Laplacian of test.
    assert 2*1-4*Q(1,2) == 0
    assert 1-4*Q(1,2) == -1
    assert 2*(-1)+4*Q(1,2) == 0
    assert Q(-1)-2*Q(1,2)+4*Q(1,4) == -1
    # Completing the square in one coordinate with widths r and s.
    x,y,z,r,s=map(Poly,'xyzrs')
    (((x-y)**2*s+(x-z)**2*r)*(r+s)
      - ((r+s)*x-s*y-r*z)**2-r*s*(y-z)**2).zero()
    # Four-dimensional volume factor, with pi^2*C_1^2 removed.
    ((r*s)**2-r*s*r*s).zero()
    # For 0<r<=s the normalized inner product is at most r/s.
    ((r+s)**2-s**2-r*(r+2*s)).zero()
    # Check a separated sequence of dyadic radii explicitly.
    radii = [Q(1,2**j) for j in range(48)]
    for i,u in enumerate(radii):
        row = 0
        for j,v in enumerate(radii):
            g = u*v/(u+v)**2
            assert g <= Q(1,2**abs(i-j))
            row += g
        assert row < 3
    print("PASS exact: scaling, Gaussian completion and 48 dyadic Gram rows")


def equations():
    a,b,f,g,K = map(Poly,'abfgK')
    A,B = a-f,b-g
    c,e = (a+f)*Q(1,2),(b+g)*Q(1,2)
    n,P,m = c+e,A-B,(a*b+f*g)*Q(1,2)
    (a*b-f*g-e*A-c*B).zero()
    (c*P-n*A+e*A+c*B).zero()
    (-e*P-n*B+e*A+c*B).zero()
    (2*c*e-m-(a*g+f*b)*Q(1,2)).zero()
    # The charge energy and two quotient terms for arbitrary linear differences.
    X,Y,x,y = map(Poly,('X','Y','x','y'))
    ((X-Y)*(K*X-Y)+(K+1)*X*Y-K*X**2-Y**2).zero()
    # Half of L_K(X^2/c) times c^3 with x=grad X, y=grad c.
    lhs = X*c**2*(-e*X-c*Y)+Q(1,2)*m*X**2*c
    lhs -= K*(c**2*x**2-2*c*X*x*y+X**2*y**2)
    rhs = -X*Y*c**3-(c*e-Q(1,2)*m)*X**2*c-K*(c*x-X*y)**2
    (lhs-rhs).zero()
    # Young remainder after -2(S-1)F <= -2 S^2 + 2 K S.
    S = Poly('S')
    (K**2-S**2+2*S**2-2*K*S-(K-S)**2).zero()
    print("PASS exact: reaction, charge, quotient, entropy and initial energy")


def powers():
    # If eta/(2p)=x in (0,1/4], the forcing margin is x(1-x)/4.
    x = Poly('x')
    ((1+x)*(1-Q(1,4)*x)-1-Q(1,2)*x-Q(1,4)*x*(1-x)).zero()
    cases=0
    for p,d in product((Q(1),Q(5,4),Q(2),Q(3),Q(11),Q(1000)),
                       (Q(1,999),Q(1,4),Q(1),Q(2),Q(80))):
        alpha=min(d/2,1/(2*p))
        eta=min(d/2,Q(1,2))
        assert min(p*(1+d-alpha),2*p,p*(1-alpha)+1) >= p+eta
        m=8*p/eta
        assert (1+eta/(2*p))*(1-1/m) >= 1+eta/(4*p)
        # A working b when d is the sparse-event gain in base 2.
        b=max(2*p,2*(1+d)/d)
        assert (1+d)*(1-1/b) >= 1+d/2
        cases+=1
    print("PASS exact: forcing margin and",cases,"moment examples")


def refresh():
    # Volume r/2 per time block with ordered refreshes and two choices of state.
    for h in range(34):
        coeff=Q(2**h,factorial(h))*Q(1,2)**h
        assert coeff==Q(1,factorial(h))
    # In 1/t,1/t surroundings the normalized time density is 2s/t^2.
    # Acting on t^{-lam} gives the following integrated one-step multiplier.
    for lam in (Q(0),Q(1,5),Q(1,2),Q(1)):
        step=Q(2)/(2-lam)
        for m in range(1,20):
            # Also integrate exp(lam*z) against Gamma(m,2), z=log(t/S_m).
            moment=Q(2**m,factorial(m-1))*factorial(m-1)/(2-lam)**m
            assert moment==step**m
            if lam==1:
                assert moment==2**m
    # Check run counts, telescoped endpoint time ratios and binomial sum.
    count=0
    for N in range(1,14):
        for bits in product((0,1),repeat=N):
            k=sum(bits)
            runs=0
            temporal=Q(1)
            j=0
            while j<N:
                if bits[j]:
                    j+=1
                    continue
                first=j
                while j<N and not bits[j]:
                    j+=1
                runs+=1
                temporal*=Q(2**first,2**j)
            assert runs<=k+1 and temporal==Q(1,2**(N-k))
            count+=1
        for k in range(1,N//4+1):
            a=Q(k,N)
            assert sum(comb(N,j) for j in range(k+1))*a**k*(1-a)**(N-k)<=1
    print("PASS exact: jump integrals, scalar moments and",count,"block patterns")


def finite_renewal():
    # A finite nonhomogeneous, two-state analogue of Sections 24 and 31.
    # There is a forced refresh at time 0. At each subsequent integer step,
    # refresh with site-dependent rational probability, then move among
    # three sites according to one of two distinct column-stochastic kernels.
    n=8
    def r(j,x): return Q(1+(2*j+x)%5,6)
    def state(j,x): return Q(1+(j+2*x)%7,8)
    def move(i,x,y):
        a,b=(Q(1,3),Q(1,2)) if i else (Q(1,2),Q(1,5))
        return (a,b,1-a-b)[(y-x)%3]
    # Here a refresh at time j occurs immediately BEFORE movement j -> j+1.
    # Count refreshes in [1,n); last-time integrals exclude time zero.
    def evolve(level,entries):
        new={}
        for (x,i,k),mass in entries.items():
            p=r(level,x) if level else Q(1)
            a=state(level,x)
            for prob,ii,hit in ((1-p,i,0),(p*a,0,1),(p*(1-a),1,1)):
                if not prob: continue
                for y in range(3):
                    key=(y,ii,k+(hit if level else 0))
                    new[key]=new.get(key,Q(0))+mass*prob*move(ii,x,y)
        return new
    hist=[{(x,0,0):Q(1,3) for x in range(3)}]
    for j in range(n): hist.append(evolve(j,hist[-1]))
    def tails(j,m):
        return [sum((s for (x,i,k),s in hist[j].items() if k>=m and x==y),Q(0))
                for y in range(3)]
    assert sum(tails(n,0))==1
    # Independently evaluate the last-refresh operator.
    def R(G):
        out=[[Q(0)]*3 for _ in range(n+1)]
        for j in range(1,n):
            for i in range(2):
                v=[G[j][x]*r(j,x)*(state(j,x) if i==0 else 1-state(j,x))
                   for x in range(3)]
                for l in range(j,n):
                    v=[sum(v[x]*move(i,x,y) for x in range(3)) for y in range(3)]
                    for y in range(3):
                        out[l+1][y]+=v[y]
                        v[y]*=1-r(l+1,y)
        return out
    G=[tails(j,0) for j in range(n+1)]
    for m in range(1,n+1):
        G=R(G)
        assert G==[tails(j,m) for j in range(n+1)]
    print("PASS exact: independent last-refresh expansion, 3 sites and 8 steps")


if __name__=="__main__":
    scaling()
    equations()
    powers()
    refresh()
    finite_renewal()
