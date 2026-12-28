"""Exact algebra and finite tests for Local-Feedback.tex.

Python 3.10+ standard library. This is not a proof of the PDE or limit steps.
"""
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


def pair():
    # D_t=x, Delta D=y, D_tt=v, Delta D_t=w, Delta^2 D=z.
    x,y,v,w,z,K=map(Poly,'xyvwzK')
    a,b=map(Poly,'ab')
    A=x-y
    B=x-K*y
    P=A-B
    H=v-(1+K)*w+K*z
    (P-(K-1)*y).zero()
    ((K-1)*w-(K*(w-z)-(w-K*z))).zero()
    ((v-w)-K*(w-z)-H).zero()
    ((v-K*w)-(w-K*z)-H).zero()
    for sign in (-1,1):
        e=Q(sign,2)
        aph,bph=a+e*A,b+e*B
        n=a*b-e*H
        # Numerator of q^sign, hence q^sign*a^sign*b^sign=n.
        (-a*b+e*H+n).zero()
        (aph*bph-n-e*(H+b*A+a*B)-Q(1,4)*A*B).zero()
        (aph-bph-(a-b)-e*P).zero()
    (H+(a+b)*A-a*P-(H+b*A+a*B)).zero()
    (H+(a+b)*B+b*P-(H+b*A+a*B)).zero()
    # If E=tau*s^gamma <= 1/2, each of x,y,z has modulus <= E/20.
    # Bound the displayed relative-error sum divided by E.
    e_max=Q(1,2)
    bound=Q(2,20)+(Q(3,20)+e_max/400)/(1-e_max/20)**2
    assert bound<1
    print("PASS exact: charge equation, sources, rate defect and margins",bound)


def entropy():
    a,b,U,Y,u,g,K=map(Poly,'abUYugK')
    Q0=U-Y
    (Q0*(K*U-Y)+(K+1)*U*Y-K*U**2-Y**2).zero()
    # Half of L_K(U^2/a) multiplied by a^3, u=grad U and g=grad a.
    lhs=U*a**2*(-b*U-a*Y)+Q(1,2)*U**2*a*(a*b)
    lhs-=K*(a**2*u**2-2*a*U*u*g+U**2*g**2)
    rhs=-U*Y*a**3-Q(1,2)*a**2*b*U**2-K*(a*u-U*g)**2
    (lhs-rhs).zero()
    print("PASS exact: quotient diffusion and mixed reaction cancellation")


def exponents():
    gamma,k=map(Poly,('gamma','k'))
    field=gamma-1
    prod=field-1
    # Integrable unit-scale covariance in R^4 gives s^2 in the spectrum.
    # Its square root supplies a factor s for a spatial test.
    (field+k+1-(gamma+k)).zero()
    (prod+Q(1,2)-(gamma-Q(3,2))).zero()
    cost=2*prod+1
    (cost-(2*gamma-3)).zero()
    error=cost*Q(1,2)+1
    mean=prod+1
    (error-mean-Q(1,2)).zero()
    for p in (1,2,5,50,500):
        g=1-Q(1,2*p)
        assert 0<g<1 and p*(g-1)>-1
    print("PASS exact: spectral test powers and square-root error gain")


def laplacian_diagram():
    # On a discrete circle, apply a positive Laplacian repeatedly.
    # The inner product with N remains positive though every input is centered.
    field=[Q(n) for n in (2,4,3,1,5,6,2)]
    def lap(v):
        return [2*a-v[j-1]-v[(j+1)%len(v)] for j,a in enumerate(v)]
    def mul(x,y):
        return sum(a*b for a,b in zip(x,y))/len(x)
    terms=[field]
    for k in range(1,13):
        terms.append(lap(terms[-1]))
        v=terms[-1]
        assert sum(v)==0
        mu=mul(v,field)
        assert mu>0
        w=terms[k//2]
        if k%2:
            assert mu==sum((w[j]-w[j-1])**2 for j in range(len(w)))/len(w)
        else:
            assert mu==mul(w,w)
    print("PASS finite: 12 orders of Laplacian cancellation on 7 sites")


def refresh():
    # Two-state discrete reference, on a three-site circle. A step refreshes
    # the state at rate depending on the site before a stochastic move.
    sites=range(3)
    states=range(2)
    inj=[(Q(1,8),Q(1,4)),(Q(1,2),Q(1,8)),(Q(1,4),Q(1,2))]
    total=[a+b for a,b in inj]
    F=[2*x-total[j-1]-total[(j+1)%3] for j,x in enumerate(total)]
    assert sum(F)==0
    mu=sum(x*y for x,y in zip(F,total))
    assert mu>0
    def motion(i,x,y):
        return ((Q(1,4),Q(3,8),Q(3,8)),(Q(3,4),Q(1,8),Q(1,8)))[i][(x-y)%3]
    def init():
        return {(y,i):sum(F[x]*inj[x][i]*motion(i,x,y) for x in sites)
                for y,i in product(sites,states)}
    def step(f,hit):
        ans={}
        for y,i in product(sites,states):
            def val(x):
                if hit:
                    return sum(f[x,k] for k in states)*inj[x][i]
                return f[x,i]*(1-total[x])
            ans[y,i]=sum(motion(i,x,y)*val(x) for x in sites)
        return ans
    def add(f,g):
        return {key:f[key]+g[key] for key in f}
    full=init()
    pieces=[full]
    for n in range(1,11):
        full=add(step(full,0),step(full,1))
        pieces=[step(pieces[0],0)]+[
            add(step(pieces[h],0),step(pieces[h-1],1))
            for h in range(1,n)]+[step(pieces[-1],1)]
        assert all(sum(f[key] for f in pieces)==full[key] for key in full)
        assert sum(full.values())==mu
    final=[sum(full[x,i] for i in states) for x in sites]
    assert max(final)>min(final)
    print("PASS finite: centered pulse, weighted total",mu,
          "and 10 steps of refresh counts")


if __name__=="__main__":
    pair()
    entropy()
    exponents()
    laplacian_diagram()
    refresh()
