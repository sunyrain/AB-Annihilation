"""Exact finite checks for Centered-Iteration.tex (Python 3.10+).

No continuum probability, asymptotic independence or PDE assertions are tested.
"""
from fractions import Fraction as Q
from math import comb
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def covariances():
    # Circular unit variance, four independent coordinates.
    for j in range(-100,101):
        r=Q(j,100)
        determinant=4-r**2
        assert determinant==(2-r)*(2+r)
        single=1/determinant-Q(1,4)
        assert single==r**2/(4*(4-r**2))
        assert Q(0)<=single/4<=Q(1,48)
    # Scale exponents for two spatial points and one time integration.
    # s^-1 each from the test, the pulse, and the rate.
    assert -1-1-1+4*Q(1,2)+1==0
    assert -2+4*Q(1,2)==0
    print("PASS exact: Gaussian covariance and four-dimensional scales")


def derivatives():
    # In one variable compare the 2k-th derivative product coefficients
    # with iterated second differentiation. The zero-derivative coefficient
    # on the independent factor has unit magnitude for every k.
    coefficients=[1]
    for k in range(1,17):
        tmp=[0]*(len(coefficients)+2)
        for j,v in enumerate(coefficients):
            for l,w in enumerate((1,2,1)):
                tmp[j+l]-=v*w
        coefficients=tmp
        assert coefficients==[(-1)**k*comb(2*k,j) for j in range(2*k+1)]
        assert coefficients[0]==(-1)**k
    # Discrete integral of the covariance on a cycle. Sum over every probe
    # before or after applying the Laplacian, as tested in Sections 10 and 12.
    n=9
    base=[Q(4),Q(1),Q(5),Q(2),Q(3),Q(7),Q(6),Q(8),Q(1)]
    def lap(values):
        return [2*x-values[i-1]-values[(i+1)%n] for i,x in enumerate(values)]
    C=[Q(1),Q(1,3),0,0,0,0,0,0,Q(1,3)]
    u=base
    v=[[base[x]*C[(x-y)%n] for x in range(n)] for y in range(n)]
    for k in range(1,11):
        u=lap(u)
        v=[lap(col) for col in v]
        assert sum(u)==0
        assert all(sum(col[x] for col in v)==sum(C)*u[x] for x in range(n))
        assert sum(a*b for a,b in zip(base,u))>0
    print("PASS exact: 16 derivative expansions and 10 discrete covariance sums")


def grams():
    # Off-diagonal row sums and three choices of squared amplitudes.
    for j in range(4,513):
        row=Q(1,2**j)*Q(1,8)
        assert row < Q(1,j)
    for N in range(4,160):
        assert sum(1 for j in range(N,2*N+1))>=N
        assert sum(Q(1,j) for j in range(N,2*N+1))>=Q(1,2)
        assert sum(Q(1,j*j) for j in range(N,2*N+1))>=Q(1,4*N)
    print("PASS finite: Gram row tails and weighted block bounds")


def centered():
    # Toy probability space with a rate field and an independent mean-zero bit.
    # The evolution is a positive linear map depending on the rate field.
    # Verify that intermediate centering changes a correlated input but
    # leaves the modulated input unchanged through every tested step.
    states=list(product(range(3),(-1,1)))
    rates=[(Q(2,3),Q(1,8)),(Q(1,2),Q(1,3)),(Q(1,8),Q(1,2))]
    mix=((Q(1,3),Q(2,3)),(Q(1,2),Q(1,2)))
    def center(field):
        means=[sum(field[w,b][i] for w,b in states)/len(states) for i in range(2)]
        return {s:tuple(field[s][i]-means[i] for i in range(2)) for s in states}
    def advance(field):
        return {(w,b):tuple(sum(rates[w][j]*mix[i][j]*field[w,b][j]
                                for j in range(2)) for i in range(2))
                for w,b in states}
    base=center({(w,b):rates[w] for w,b in states})
    mod={(w,b):tuple(b*z for z in base[w,b]) for w,b in states}
    old=base
    new=base
    for m in range(1,13):
        old=advance(old)
        new=center(advance(new))
        mod=advance(mod)
        assert mod==center(mod)
        if m>=2:
            assert center(old)!=new
        assert all(mod[w,b]==tuple(b*z for z in old[w,b]) for w,b in states)
    print("PASS finite: ordinary and stepwise centered iteration through 12 steps")


if __name__=="__main__":
    covariances()
    derivatives()
    grams()
    centered()
