"""Verify analytic quadrature error, sign projections and the final inequality.
Run the other enclosures first. Requires python-flint 0.9.0.
"""
from flint import arb,acb,ctx
from pathlib import Path
from math import factorial,comb,prod
from fractions import Fraction
import argparse, csv
if not __debug__:
    raise RuntimeError('Run without -O')
ctx.prec=112
p=Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sum", nargs="?", type=Path, default=p/"sum.txt")
parser.add_argument("--moments", type=Path, default=p.parent/"tail/intervals.csv")
args = parser.parse_args()
pi=arb.pi()
rho=arb(129)/100
mu=(2/pi).sqrt()
Z=arb(0)
# Enclose the upper half of the ellipse. The other half is its conjugate.
# 0 <= theta <= pi, including the endpoints.
for j in range(32768):
    sn,cs=(pi*arb(2*j+1,1)/65536).sin_cos()
    z=acb(2+(rho+1/rho)*cs,(rho-1/rho)*sn)/4
    assert abs(z)<arb('1.02') and abs(1-z)<arb('1.02')
    x=1-z**2*(3-2*z)
    y=1-z**4*(5-4*z)
    assert x.real>arb('-.006') and (x*x).real>arb('-.0045')
    assert (x-x*x).real>arb('-.006')
    assert y.real>arb('-.018') and (y*y).real>arb('-.018')
    for f in (x,y):
        assert abs(f)<arb('1.01') and abs(1-f*f)<arb('1.02')
print('Bernstein ellipse enclosures passed.')
o=range(1,64,2)
e=range(2,21,2)
def df(n):
    return prod(range(n,0,-2))
cost=sum(Fraction(df(m-2)*df(n-3)*df(m+n-2*k-2),
                  factorial(k)*factorial(m-k)*factorial(n-k))
         for m in o for n in e for k in range(1+min(m,n)))
assert cost<5*10**10
qerr=8*10**13*(5*10**10)*rho**(-312)/(1-1/rho)
assert qerr<arb('0.00000001')
print('Tensor Gauss error at most',qerr)
quad=arb(args.sum.read_text(encoding="ascii").strip())
assert quad.rad()<arb('1e-15')
base=2/pi*(quad+arb(0,'1e-8'))
# Hermite coefficients and projection to a fixed Gaussian.
a={}; ip={};par={};v={}
with args.moments.open(encoding="ascii", newline="") as file:
    for expected, row in enumerate(csv.DictReader(file), 1):
        j=int(row['n'])
        assert j == expected, "Unexpected moment order"
        a[j]=(-1)**((j-1)//2)*arb(row['w']).sqrt()
        ip[j]=arb(row['I'])
        par[j]=a[j]*((j%2)-ip[j])
        v[j]=arb(row['orthogonal_variance'])
        assert v[j].overlaps(arb(row['w'])*(arb(row['J'])-ip[j]**2))
        assert (par[j]**2).overlaps(arb(row['parallel_variance']))
assert len(v) == 96, "Expected 96 rows of moments"
def sig(i,j):
    if (i+j)%2==0:return Z
    x,y=(i,j) if i%2 else (j,i)
    l,h=(x-1)//2,y//2
    return (-1)**(l+h)*mu*(arb(x*comb(2*l,l)*comb(2*h,h))/4**(l+h)).sqrt()/(x-y)
shift=sum(a[m]*par[n]*sig(m,n) for m in o for n in e)/mu
print('Unshifted, shift, sum',base,shift,base+shift)
def parallel(low,cut):
    return (sum(par[i]**2 for i in low)-sum(sum(sig(i,j)*par[i] for i in low)**2 for j in range(cut+1))).sqrt()
# No odd transfer calculation. On the even orders use Cauchy with weights i.
d_perp=sum(v[i] for i in o).sqrt()
T=Z
for k in range(1,21):
    T=T.max(sum((1-sum(sig(i-k,j)**2 for j in range(64-k)))/i for i in e if i>=k))
e_perp=(T*sum(i*v[i] for i in e)).sqrt()
r=parallel(o,20),d_perp
s=parallel(e,63),e_perp
print('Lost norms (odd and even)',r,s)
b=arb('0.000058').sqrt(),arb('0.001866').sqrt()
y=arb('0.001600').sqrt(),arb('0.000149').sqrt()
err=sum(r[i]*y[i]+s[i]*b[i]+b[i]*y[i] for i in range(2))/mu
print('Relative tail error at most',err)
low=base+shift-err
print('Lower certificate for B',low)
print('Lower certificate for A+B',low+arb('0.2375'))
assert base+shift>arb("-0.0620711") and err<arb("0.01590")
assert r[0]<arb("0.02920") and r[1]<arb("0.36200")
assert s[0]<arb("0.13825") and s[1]<arb("0.11300")
assert low>arb("-0.0780") and low+arb("0.2375")>arb("0.1595")
assert low+arb('0.2375')>arb(5)/32
# Match the one-sided hypotheses in lean/Bounds.lean explicitly.
assert arb("3.14159") < pi < arb("3.14160")
assert arb("-0.028894717") < quad < arb("-0.028894715")
assert shift > arb("-0.04367596")
print("Inputs to the coefficient comparison checked.")
