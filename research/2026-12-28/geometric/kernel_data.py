"""Finite Fourier-Hermite projection for three-dimensional two-species annihilation.

A row has total Wiener order n. The spatial Fourier Hermite order is 2*d.
All arithmetic used for enclosures is python-flint 0.9.0 (Arb).
The I_n and J_n kernels are from J. Qiu, Version 2, Appendix B,
https://doi.org/10.5281/zenodo.25314881 (CC BY 4.0).
Adapted from the separate projection paper by J. Qiu (28 December 2026).
"""
from math import comb
from functools import lru_cache
from flint import arb as R, acb, arb_mat, ctx
from argparse import ArgumentParser
from time import monotonic

if not __debug__:
    raise RuntimeError("Run without -O, -OO or PYTHONOPTIMIZE")
ctx.prec=288
PI=R.pi()
MU=(2/PI).sqrt()
ZERO=R(0)
ONE=R(1)
RHO=R(6)/5
ORDER=768
EPS=R(10)**-88
MAX_N=1024
MAX_D=24

def out(*z):
    print(*(a.str(14) if isinstance(a,R) else a for a in z),flush=True)

@lru_cache(None)
def central(h):
    return R(comb(2*h,h))/4**h

@lru_cache(None)
def hz(n):
    return ZERO if n%2 else ((-1)**(n//2))*central(n//2).sqrt()

@lru_cache(None)
def coeff(n):
    j=(n-1)//2
    return ((-1)**j)*MU*(central(j)/((2*j+1)*(1 if n%2 else n))).sqrt()

@lru_cache(None)
def sign_matrix(i,j):
    if i%2==j%2:
        return ZERO
    x,y=(i,j) if i%2 else (j,i)
    k,h=(x-1)//2,y//2
    return ((-1)**(k+h))*MU*(x*central(k)*central(h)).sqrt()/(x-y)

@lru_cache(None)
def rising_half(n,j):
    # (n/2)_j / j!
    if j==0:
        return ONE
    return rising_half(n,j-1)*(n+2*j-2)/(2*j)

def ellipse():
    # Integration after v = 1-(1-x^4)^4. Bounds on the boundary give the
    # whole ellipse by the maximum principle for real parts and moduli.
    L=32768
    for j in range(L):
        sn,cs=(PI*R(2*j+1,1)/(2*L)).sin_cos()
        x=acb(2+(RHO+1/RHO)*cs,(RHO-1/RHO)*sn)/4
        v=1-(1-x**4)**4
        assert v.real>R("-.0006") and abs(v)<R("1.02")
        assert abs(1-v*v)<R("1.004") and abs(16*x**3*(1-x**4)**3)<160
    # Bounds for pi_n(v)*v'(x), lambda, a for both J_n formulas.
    floor=1-MAX_N*R(".0006")
    base=160*R(3)*MAX_N/2*R("1.004")**(3*MAX_N//4)*R("2.02").sqrt()/floor**R("2.5")
    assert base<R(10)**9 and R("2.02")/floor<6
    assert R("2.02")/R(".9994")<3
    # |a|<3, Re a>0, so both correction kernels have modulus <100.
    assert (3+4*9+8*27)<300 and 3*(1+2*R(3).sqrt())/3<100
    sup=R(10)**9 * (R("1.02")*6)**MAX_D
    error=4*sup*RHO**(-2*ORDER)/(1-1/RHO)
    assert error<EPS
    out("Elliptic quadrature error",error,"<",EPS)

@lru_cache(None)
def nodes():
    result=[]
    for j in range(ORDER):
        z,w=R.legendre_p_root(ORDER,j,weight=True)
        x=(1+z)/2
        v=1-(1-x**4)**4
        jac=16*x**3*(1-x**4)**3
        assert 0<v<1
        step=(1-x**4)**3*(1+v).sqrt().sqrt()**3
        result.append((v,step,(1+v).sqrt()*jac*w*3/4))
    return tuple(result)

def vectors(A,l):
    result=[]
    for d,row in enumerate(A,1):
        w=[u*l**s for s,u in enumerate(row)]
        # Iterated forward sums evaluate the binomial transform.
        for j in range(d+1):
            h=d-j
            if l>1 or h==0:
                result.append(w[0]*(rising_half(3,j)*rising_half(3*(l-1),h)).sqrt())
            w=[x+y for x,y in zip(w,w[1:])]
    return result

import numpy as np
from pathlib import Path
PACK=10**15
PORTABLE_EPS=1e-15

def integrate(n,D):
    p=[ZERO]*(D+1)
    l=[ZERO]*(D+1)
    r=[ZERO]*(D+1)
    adj=fwd=ZERO
    for v,step,c in nodes():
        den=1+n*v
        w=c*n*step**(n-1)/(den*den*den.sqrt())
        f=(1+v)/den
        h=(1-v)/den
        a=den/(1+n)
        adj+=w*a*(1+4*a-8*a*a)/3
        a=den/(n*(1+v))
        t=a.sqrt()
        fwd+=w*a*(1+2*t)/(3*(1+t)**2)
        p[0]+=w
        u1=u2=u3=w
        for i in range(1,D+1):
            u1*=v;u2*=h;u3*=f
            p[i]+=u1;l[i]+=u2;r[i]+=u3
    p=[x+R(0,EPS) for x in p]
    adj+=R(0,EPS);fwd+=R(0,EPS)
    def channel(eps,col):
        M=[p]+[[x+R(0,EPS)]+[ZERO]*D for x in col[1:]]
        for j in range(1,D+1):
            for i in range(1,D+1):
                M[j][i]=(M[j-1][i-1]+eps*M[j-1][i]-M[j][i-1])/n
        return [[(eps**d)*((-eps)**s)*(M[s][d]-2*s*M[s][d-1]/(3*n))
                 for s in range(d+1)] for d in range(1,D+1)]
    return (p[0],adj,fwd),channel(-1,l),channel(1,r)

def matrices(N=384,D=24,K=12):
    assert K<=2*D and 1<=N<=MAX_N and 1<=D<=MAX_D
    ellipse()
    scalar=[(ZERO,ZERO,ZERO)]
    sites=[None]*(2*N)
    for i in range(1,MAX_N+1):
        t,l,r=integrate(i,D if i<=N else 0)
        scalar.append(t)
        if i<=N:sites[i-1]=l; sites[N+i-1]=r
        if i%128==0:out("integral orders",i)
    yield scalar
    ref=[[row[0]+row[j]-row[0]**2 for row in scalar[1:N+1]] for j in (1,2)]
    rem=ref[0]+ref[1]
    prev=[]
    for k in range(1,K+1):
        M=arb_mat([vectors(v,k) for v in sites])
        A=M*M.transpose()
        del M
        for j,g in enumerate(prev,1):
            A-=g*comb(k,j)
        prev.append(A)
        scale=[R(comb(n,k)).sqrt() for n in range(1,N+1)]*2
        H=np.zeros((2*N,2*N),np.int64)
        for i in range(2*N):
            rem[i]-=A[i,i]*scale[i]*scale[i]
            assert rem[i]>0 or (i==N and rem[i].contains(0)),(i,k,rem[i])
            wi=scale[i]*PACK
            for j in range(i+1):
                u=A[i,j]*wi*scale[j]
                # Keep signed integers, each within 1/PACK after division.
                v=int((u.mid()+R(".5")).floor().unique_fmpz())
                assert abs(u-v)<1
                H[i,j]=H[j,i]=v
        out("block",k,"retained slots")
        yield H

def enhanced():
    global PI,MU,ZERO,ONE,RHO,ORDER,EPS,MAX_N,MAX_D
    ctx.prec=640
    PI=R.pi()
    MU=(2/PI).sqrt()
    ZERO=R(0)
    ONE=R(1)
    RHO=R(6)/5
    ORDER=1664
    EPS=R(10)**-167
    MAX_N=128
    MAX_D=96
    nodes.cache_clear()
    rising_half.cache_clear()

def scalar_pack(data):
    ans=[]
    for row in data:
        line=[]
        for x in row:
            t=x*PACK
            k=int((t.mid()+R(".5")).floor().unique_fmpz())
            assert abs(t-k)<1
            line.append(k)
        ans.append(line)
    return np.array(ans,dtype=np.int64)

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--N",type=int,default=384)
    parser.add_argument("--D",type=int,default=24)
    parser.add_argument("--K",type=int,default=12)
    parser.add_argument("--enhanced",action="store_true")
    parser.add_argument("--folder",type=Path,default=Path("tmp"))
    args=parser.parse_args()
    if args.enhanced:
        enhanced()
        args.N,args.D,args.K=128,96,18
    args.folder.mkdir(exist_ok=True)
    data=matrices(args.N,args.D,args.K)
    np.save(args.folder/"order.npy",scalar_pack(next(data)),allow_pickle=False)
    for i,H in enumerate(data,1):
        np.save(args.folder/f"layer-{i:02d}.npy",H,allow_pickle=False)
    out("PASS on the scalar data and finite coefficient matrices.")
