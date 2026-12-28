"""Pure-Python rational audit of the finite comparison cells.

This independent checker takes the tabulated coefficient floors as inputs.
It does not validate the projections or the small-contrast analytic constants.
"""
from fractions import Fraction as F
from math import isqrt
import csv
from argparse import ArgumentParser

if not __debug__:
    raise RuntimeError("run without -O, -OO or PYTHONOPTIMIZE")

def bracket(x):
    q=10**42
    m=isqrt(x.numerator*q*q//x.denominator)
    assert m*m*x.denominator<=q*q*x.numerator<(m+1)**2*x.denominator
    return F(m,q),F(m+1,q)

def atan_inv(n):
    a=sum((F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(45)),F(0))
    return a-F(1,91*n**91),a

l1,u1=atan_inv(5)
l2,u2=atan_inv(239)
pilo=16*l1-4*u2
mu=bracket(2/pilo)[1]
assert F("0.79788")<mu<F("0.79789")

def test(num,FJ):
    r=F(num,100000)
    a,b=bracket(1-r*r)
    x,y=2*r/(1+b),2*r/(1+a)
    z=y*y/4
    fl=FJ[0]+FJ[1]*x+sum(FJ[j]*y**j for j in range(2,5))
    assert fl>0 and 0<x<=y<F(".1")
    pred=bracket(2/((1+bracket(1+z)[0])*bracket(1-z)[0]))[1]
    assert fl/mu>pred
    return (fl/mu-pred)/y**2

def run(path):
    with open(path,newline="",encoding="ascii") as f:
        reader=csv.reader(f)
        title=next(reader)
        assert len(title)==10
        lines=[list(map(int,row)) for row in reader]
    assert len(lines)==29
    left=170
    smallest=None
    for index,(a,b,t,*v) in enumerate(lines,1):
        assert left==a<b and 0<t<100000 and len(v)==7
        c=[F(w,10**12) for w in v[:5]]
        assert c[0]>0 and c[1]>0 and max(c[2:])<0
        l,h=[(test(i,c)*10**6)//1 for i in (a,b)]
        assert [l,h]==v[-2:] and min(l,h)>100
        left=b
        key=(min(l,h),index)
        smallest=min(smallest,key) if smallest is not None else key
    assert left==8000
    assert smallest==(121,29),smallest
    print("PASS on 29 rational endpoint pairs, 0.00170 through 0.08000.")
    print("Minimum outward floor is 121 millionths on cell 29.")
    print("Assumes the five lower coefficients on each row. See verify.py.")

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("table",nargs="?",default="cells.csv")
    run(parser.parse_args().table)
