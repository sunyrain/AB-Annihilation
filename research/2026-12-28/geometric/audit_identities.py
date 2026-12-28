"""Supplementary checks by raw Gaussian moments and the T^2 semigroup.

Run after rebuild.py. Independent identities are used as diagnostics,
not as inputs to the coefficient inequalities.
"""
from pathlib import Path
import csv
from math import factorial
import numpy as np
from flint import arb_mat,ctx,arb as R
from factor_data import N,M,P,L,K
import shift_data as analytical
import kernel_data as kernel

if not __debug__:
    raise RuntimeError("run without optimization flags")

def raw_sign(table):
    # Recompute a square of the sign matrix by monomial integrals.
    A=analytical.BoundInputs()
    B=20
    h=[[1],[0,1]]
    for n in range(1,B-1):
        a=[0]+h[n]
        for i,z in enumerate(h[n-1]):
            a[i]-=n*z
        h.append(a)
    D=arb_mat([[R(a[j])/R(factorial(i)).sqrt() if j<len(a) else R(0)
                for j in range(B)] for i,a in enumerate(h)])
    thresholds=[0]
    with open(table,newline="",encoding="ascii") as f:
        thresholds.extend(int(row["t_1e6"]) for row in csv.DictReader(f))
    count=0
    for packed in thresholds:
        t=R(packed)/10**6
        s=analytical.Shift(t,A)
        m0=(t/R(2).sqrt()).erf()
        m1=(2/R.pi()).sqrt()*(-t*t/2).exp()
        moments=[m0,m1]
        for j in range(2,2*B):
            moments.append((j-1)*moments[j-2]+m1*(-t)**(j-1))
        z=D*arb_mat([[moments[i+j] for j in range(B)] for i in range(B)])*D.transpose()
        for i in range(B):
            for j in range(B):
                assert abs(P*z[i,j]-s.M[i][j])<2
                count+=1
            assert z[i,0].overlaps(s.p[0][i]) and z[i,1].overlaps(s.p[1][i])
    print("PASS on",count,"shifted Hermite entries by Gaussian monomial integration.",flush=True)

def bounds(folder,n,k):
    diag=np.zeros((3,n),np.int64)
    for j in range(1,k+1):
        g=np.load(Path(folder)/f"layer-{j:02d}.npy",allow_pickle=False,mmap_mode="r")
        assert g.shape==(2*n,2*n)
        diag[0]+=g[:n,:n].diagonal()
        diag[1]+=g[n:,n:].diagonal()
        diag[2]+=g[:n,n:].diagonal()
    assert int(diag[1,0])*8==3*P and int(diag[2,0])*32==-3*P
    return [[R(int(x),k)/P for x in row] for row in diag]

def semigroup():
    # Keep the same validated ellipse but increase quadrature order.
    # The additional ratio 5 n s / (2+2 n s) has modulus < 10^4.
    ctx.prec=288
    kernel.PI=R.pi()
    kernel.RHO=R(6)/5
    kernel.ORDER=896
    kernel.MAX_D=8
    kernel.EPS=R(10)**-110
    kernel.nodes.cache_clear()
    kernel.ellipse()
    assert R(5)*N*R("1.02")/(2*(1-N*R(".0006")))<10**4
    assert R(10)**4<(R("1.02")*6)**8
    coarse=bounds("tmp/high",N,L)
    fine=bounds("tmp/enhanced",M,K)
    grid=kernel.nodes()
    order=np.load("tmp/high/order.npy",allow_pickle=False).tolist()
    best=R(0)
    for n in range(1,N+1):
        I=J=U=V=R(0)
        for s,step,c in grid:
            d=1+n*s
            w=c*n*step**(n-1)/(d**2*d.sqrt())
            I+=w
            J+=w*(5*n*s)/(2*d)
            aa=d/(1+n)
            U+=w*aa*(1+4*aa-8*aa**2)/3
            ff=d/(n*(1+s))
            V+=w*ff*(1+2*ff.sqrt())/(3*(1+ff.sqrt())**2)
        I,J,U,V=[v+R(0,kernel.EPS) for v in (I,J,U,V)]
        for v,x in zip((I,U,V),order[n]):
            assert abs(v*P-x)<1
        va=I+U-I*I
        vf=I+V-I*I
        assert va<1 and vf<1 and va>0 and vf>0
        for a,b,c in ((coarse,fine) if n<=M else (coarse,)):
            A=va-a[n-1]
            F=vf-b[n-1]
            H=J-I*I-c[n-1]
            if n==1:
                assert F.contains(0) and H.contains(0)
            else:
                assert A>0 and F>0 and abs(H)<(A*F).sqrt(),(n,A,F,H)
                best=best.max(abs(H)/(A*F).sqrt())
    print("PASS on 1024 scalar triples, 1152 mixed diagonal checks and both first rows.")
    print("Upper bound on largest mixed residual correlation",best.upper().str(10))

if __name__=="__main__":
    raw_sign("cells.csv")
    semigroup()
