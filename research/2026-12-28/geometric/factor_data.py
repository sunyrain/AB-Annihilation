"""Exact checking of integer Gram factors and analytic omitted-mode caps.

No floating-point eigenvalue or pivot decision is used as a proof. The short
integer factors suggested by NumPy are checked against the original Arb
enclosures by products in Z using FLINT. See the working paper, sections 4–6.
"""
from flint import fmpz_mat, arb as R, ctx
import numpy as np
from pathlib import Path
from math import comb
from argparse import ArgumentParser

if not __debug__:
    raise RuntimeError("run without -O, -OO or PYTHONOPTIMIZE")
N=1024
M=128
L=12
K=18
P=10**15
FOLDER=Path("tmp")
ctx.prec=192

def propose(g):
    # Pivot selection is entirely outside the trusted computation.
    G=g.astype(float)/P
    d=G.diagonal().copy()
    rows=[]
    for count in range(120):
        j=int(np.argmax(d))
        if d[j] < 9e-14:
            break
        a=G[j].copy()
        for r in rows:
            a-=r[j]*r
        a/=np.sqrt(d[j])
        rows.append(a)
        d-=a*a
    assert rows
    return np.rint(P*np.stack(rows,1)).astype(np.int64)

def verify(g,coeff):
    # g/P is a packed Gram or a difference of two packed Grams.
    # g/P is within 2/P of the true matrix. The integer calculation
    # proves that B B^T/P^2 is within 200/P of the true matrix.
    assert coeff.dtype==np.int64 and coeff.shape[0]==len(g)
    C=fmpz_mat(coeff.tolist()).transpose()
    err=0
    for j in range(0,len(g),128):
        z=fmpz_mat(coeff[j:j+128].tolist())*C-fmpz_mat(g[j:j+128].tolist())*P
        for row in z.tolist():
            err=max(err,-int(min(row)),int(max(row)))
    assert err<=198*P,err
    return (err+P-1)//P+2

def factors():
    big,sm=FOLDER/"high",FOLDER/"enhanced"
    diag=[np.zeros((2,n+1),np.int64) for n in (N,M)]
    for k in range(1,K+1):
        f=f"layer-{k:02d}.npy"
        if k<=L:
            g=np.load(big/f,allow_pickle=False)
            assert g.shape==(2*N,2*N) and g.dtype==np.int64
            diag[0][:,1:]+=g.diagonal().reshape(2,N)
            v=propose(g)
            err=verify(g,v)
            np.save(FOLDER/("base-"+f),v,allow_pickle=False)
            print("base",k,"rank",v.shape[1],"error in units of 1/P",err,flush=True)
        h=np.load(sm/f,allow_pickle=False)
        assert h.shape==(2*M,2*M) and h.dtype==np.int64
        diag[1][:,1:]+=h.diagonal().reshape(2,M)
        if k<=L:
            i=np.r_[0:M,N:N+M]
            h-=g[np.ix_(i,i)]
        v=propose(h)
        err=verify(h,v)
        np.save(FOLDER/("fine-"+f),v,allow_pickle=False)
        print("fine",k,"rank",v.shape[1],"error in units of 1/P",err,flush=True)
    for name,d in zip(("base","fine"),diag):
        np.save(FOLDER/(name+"-diagonal.npy"),d,allow_pickle=False)

def ceil_upper(x):
    return int(x.upper().ceil().unique_fmpz())

def adj_caps(H=192):
    # A mode k<n has at least one reference slot. Compute an
    # outward sum for the Minkowski bound on the omitted frequencies.
    D=96
    result=np.ones((K+1,M+1),np.int64)*P
    for k in range(1,K+1):
        alpha=R(3*k)/2+2
        bound=R(1)
        for i in range(D-1):
            bound*= (alpha+i)/(i+1)
        for n in range(k+1,M+1):
            h=R(0)
            for j in range(H):
                lo=R(j)/H
                hi=R(j+1)/H
                c=lambda v:v*(1+k*(1-v)/(1+n*v))
                a=c(lo)
                z=R(1) if j+1==H else c(hi)**2
                # W and 1+d^2[...] in the integral bound.
                W=(R(3*n)/2*(1+hi).sqrt()*(1-lo*lo)**(R(3*(n-k-1))/4)
                   /(1+n*lo)**(R(7)/4)*((1+hi)/(1+(n-k)*lo)/(1+a))**R(".75"))
                d=R(2*k)/(3*n*(1+(n-k)*lo)*(1+a))
                t=1+d*d*(R("1.5")*(1-a*a)+R("3.75")*z)
                if j+1==H:
                    prob=R(1)
                else:
                    prob=bound*z**(D-1)
                    if not (prob<R("1e-26")):
                        prob=z.beta_lower(D-1,alpha,regularized=True)
                        assert prob.is_finite() and prob>0
                h+=W*(t*prob).sqrt()
            v=comb(n,k)*(h/H)**2
            result[k,n]=min(P,ceil_upper(v*P))
        print("omitted adjoint cap",k,"first four",result[k,k+1:k+5].tolist(),flush=True)
    np.save(FOLDER/"adj-caps.npy",result,allow_pickle=False)

def fwd_caps(H=256):
    # On the forward branch tau=v. Its collective variance parameter
    # can have either sign. Square before taking absolute majorants.
    D=96
    result=np.ones((K+1,M+1),np.int64)*P
    result[1,1]=0 # C h_1 has Fourier degrees 0 and 2 only.
    for k in range(1,6):
        alpha=R(3*k)/2+2
        bound=R(1)
        for i in range(D-1):
            bound*=(alpha+i)/(i+1)
        for n in range(k+1,M+1):
            h=R(0)
            for j in range(H):
                x=R(j)/H
                y=R(j+1)/H
                l=(1+x)/(1+n*x)
                t=(1+y)/(1+n*y)
                c=y*abs(1-k*l).max(abs(1-k*t))
                assert c<1
                q=c*c
                p=q if k==1 else q.max(y*y)
                d=2*k*l/(3*n)
                w=(R(3*n)/2*(1-x*x)**(R(3*(n-k))/4)*(1+y).sqrt()
                    /(1+n*x)**R("2.5")/(1-q)**R(".75"))
                u=2*(1+d*d*(R("1.5")/(1-q)+R("3.75")*q/(1-q)**2))
                if j+1==H and k>1:
                    prob=R(1)
                else:
                    prob=bound*p**(D-1)
                    if not (prob<R("1e-26")):
                        prob=p.beta_lower(D-1,alpha,regularized=True)
                        assert prob.is_finite() and prob>0
                h+=w*(u*prob).sqrt()
            result[k,n]=min(P,ceil_upper(comb(n,k)*(h/H)**2*P))
        print("omitted forward cap",k,"first four",result[k,k+1:k+5].tolist(),flush=True)
    np.save(FOLDER/"fwd-caps.npy",result,allow_pickle=False)

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--caps-only",action="store_true")
    parser.add_argument("--factors-only",action="store_true")
    args=parser.parse_args()
    assert not (args.caps_only and args.factors_only)
    if not args.caps_only:
        factors()
    if not args.factors_only:
        adj_caps()
        fwd_caps()
    print("PASS on requested factor and omitted-mode checks.")
