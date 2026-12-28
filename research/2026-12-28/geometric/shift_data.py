"""Integer linear algebra for the scalar-threshold comparison.

M_ij is packed to within 2/P. Every contraction with the stored factors is
evaluated over Z. The last rounding margins use the row l1 estimates in
the paper. Within this module a plain integer is unscaled unless stated.
"""
from factor_data import N,M,L,K,P,FOLDER,ceil_upper
import numpy as np
from flint import arb as R,fmpz_mat,ctx
from operator import mul
from time import monotonic

ctx.prec=192
Z=R(0)
ONE=R(1)
MU=(2/R.pi()).sqrt()
Q=ONE/R(2).sqrt()
EPS=ONE/P
E0=R("4e-12")
E1=R("12e-12")
PI=R.pi()

def show(*z):
    print(*(a.str(13) if isinstance(a,R) else a for a in z),flush=True)

def upper(x):
    y=R(x)
    assert y.is_finite(),y
    return y.upper()

def nonneg(x):
    y=upper(x)
    return y if y>0 else Z

def rt(x):
    return upper(nonneg(x).sqrt())

def cap(x,y):
    return upper(R(x).min(R(y)))

def dot(u,v):
    assert len(u)==len(v)
    return sum((a*b for a,b in zip(u,v)),Z)

def sq(v):
    return dot(v,v)

def cvec(x,q=P):
    v=int((x.mid()*q+R(".5")).floor().unique_fmpz())
    assert abs(q*x-v)<1
    return v

def load(f):
    return np.load(FOLDER/f,allow_pickle=False)

class BoundInputs:
    def __init__(self):
        raw=load("high/order.npy").tolist()
        assert len(raw)==N+1 and raw[0]==[0,0,0]
        self.i0=[v[0] for v in raw]
        self.I=[Z]+[R(x,1)/P for x in self.i0[1:]]
        self.C=[ONE-x for x in self.I]
        self.j=[[Z]+[R(v[j+1],1)/P for v in raw[1:]] for j in range(2)]
        self.v=[[x+y-x*x for x,y in zip(self.I,z)] for z in self.j]
        self.diag=[]
        self.rem=[]
        self.B=[]
        for name,count,n in (("base",L,N),("fine",K,M)):
            a=load(name+"-diagonal.npy").tolist()
            assert len(a)==2 and all(len(t)==n+1 for t in a)
            b=[[Z]+[R(x,count)/P for x in t[1:]] for t in a]
            self.diag.append(b)
            rem=[]
            for i in range(2):
                r=[nonneg(x-y) for x,y in zip(self.v[i],b[i])]
                assert all(x<1 for x in r)
                rem.append(r)
            self.rem.append(rem)
            self.B.append([load(f"{name}-layer-{k:02d}.npy").tolist() for k in range(1,count+1)])
        self.rcaps=[load("adj-caps.npy").tolist(),load("fwd-caps.npy").tolist()]

class Shift:
    def __init__(self,t,A):
        assert 0<=t<R(".1")
        self.t=t
        g=MU*(-t*t/2).exp()
        sqr=[R(j).sqrt() for j in range(N+2)]
        h=[ONE,-t]
        for j in range(1,N):
            h.append((-t*h[j]-sqr[j]*h[j-1])/sqr[j+1])
        p=[(t/R(2).sqrt()).erf()]+[g*h[j-1]/sqr[j] for j in range(1,N+1)]
        f=[g]+[p[j-1]/sqr[j]-t*p[j] for j in range(1,N+1)]
        assert all(abs(x)<1 for x in p+f)
        self.p=[p,f]
        self.pp=[[cvec(x) for x in row] for row in self.p]
        self.E=[[x*y for x,y in zip(A.C,row)] for row in self.p]
        self.M=[[0]*(N+1) for _ in range(N+1)]
        diag=p[0]
        a=[Z]+[g*sqr[j]*h[j-1] for j in range(1,N+1)]
        assert all(abs(x)<2 for x in h) and all(abs(x)<50 for x in a)
        T=10**19
        ah=[cvec(x,T) for x in a]
        hh=[cvec(x,T) for x in h]
        D=T*T//P
        for j,row in enumerate(self.M):
            if j:
                diag+=p[j]*h[j]
            row[j]=cvec(diag)
            aj,hj=ah[j],hh[j]
            for i in range(j):
                z=(aj*hh[i]-ah[i]*hj)//((j-i)*D)
                row[i]=self.M[i][j]=z
        # Every off-diagonal entry differs by < 1/P + 105/T < 2/P.
        mat=fmpz_mat(self.M)
        u=mat*fmpz_mat([[(P-v)*x for v,x in zip(A.i0,line)] for line in self.pp]).transpose()
        self.W=[[R(int(x))/P**3+R(0,E0) for x in line] for line in u.transpose().tolist()]
        self.s=[line.copy() for line in self.W]
        self.s[0][0]-=ONE/2
        self.s[1][1]-=ONE/2

    def projected(self,A):
        # The packed matrices have row blocks indexed by total degree 1..n.
        # The second family supplies just the additional orthogonal sectors.
        self.blocks=[]
        for level,n in enumerate((N,M)):
            U=fmpz_mat([row[:n] for row in self.M[:N]])
            zz=[[0]*(N+1) for _ in range(2)]
            yy=[[0]*(n+1) for _ in range(2)]
            for k,C in enumerate(A.B[level],1):
                d=len(C[0])
                u,v=C[:n],C[n:]
                B=[[self.pp[0][i]*z for z in u[i-1]]+[self.pp[1][i]*z for z in v[i-1]]
                   for i in range(k,n+1)]
                B+=[[0]*(2*d)]*(k-1)
                c=U*fmpz_mat(B)
                for j,row in enumerate(c.tolist()[:N+1-k],k):
                    x=list(map(int,row[:d]))
                    y=list(map(int,row[d:]))
                    zz[0][j]+=sum(map(mul,x,x))
                    zz[1][j]+=sum(map(mul,y,y))
                    if j<=n:
                        yy[0][j]+=sum(map(mul,x,v[j-1]))
                        yy[1][j]+=sum(map(mul,y,u[j-1]))
            # At most 18 sectors at a level. The true norm squares are
            # nonnegative. Retain the lower endpoints for leakage.
            zz=[[Z]+[R(z)/P**6+R(0,E1) for z in row[1:]] for row in zz]
            yy=[[Z]+[R(y)/P**4+R(0,E1) for y in row[1:]] for row in yy]
            self.blocks.append((zz,yy))
        self.zz=[[nonneg(x+y) for x,y in zip(a,b)] for a,b in zip(self.blocks[0][0],self.blocks[1][0])]
        self.yy=[[x+y for x,y in zip(a,b+[Z]*(N-M))] for a,b in zip(self.blocks[0][1],self.blocks[1][1])]

    def cumulative(self):
        # Hilbert-Schmidt caps from input >m to output 1..j, k>=1.
        # Products over Python arbitrary-precision integers, not int64.
        a=np.array([row[:N] for row in self.M[:N]],dtype=object)
        d=np.cumsum(P*P+130*P-np.cumsum(a*a,axis=1),axis=0)
        self.prefix={}
        for m in (M,N):
            w=[0]
            for j in range(1,m+1):
                val=max(d.diagonal(m-j)[:j])
                w.append(min(P*P,max(w[-1],val)))
            self.prefix[m]=[R(z)/P**2 for z in w]+[ONE]*(N-m)

    def schur(self,r):
        # For the two low remainders, bound the mass of their sign
        # products in orders above m using a weighted row-sum inequality.
        w=[[ceil_upper(nonneg(x)*P) for x in a] for a in r]
        self.leak={}
        for m in (M,N):
            best=[[0]*(M+1) for _ in range(2)]
            for k in range(1,M+1):
                a=fmpz_mat([v[:M+1-k] for v in self.M[:m+1-k]])
                g=a.transpose()*a
                for j,v in enumerate(g.tolist(),k):
                    z=list(map(int,v))
                    z[j-k]-=P*P
                    z=[abs(x)+130*P for x in z]
                    for i in (0,1):
                        q=sum(map(mul,z,w[i][k:]))
                        best[i][j]=max(best[i][j],q)
            self.leak[m]=[rt(R(sum(map(mul,w[i],best[i])))/P**4) for i in (0,1)]

    def residual(self,A,r):
        # Per-output low remainder caps. The first branch also uses
        # frequency tails on the sectors k<=18.
        w=[[ceil_upper(nonneg(x)*P) for x in a] for a in r]
        out=[[0]*(N+1) for _ in range(2)]
        add=[[0]*(N+1) for _ in (0,1)]
        pairs=Z
        H=np.zeros((N+1,M+1),dtype=np.int64)
        B=np.abs(np.array([row[:M] for row in self.M[:N]],dtype=np.int64))+2
        for k in range(1,M+1):
            a=B[:N+1-k,:M+1-k]
            H[k:,k:]=np.maximum(H[k:,k:],a)
            wt=[v[k:] for v in w]
            if k<=K:
                for i in (0,1):
                    wt[i]=[min(v,ceil_upper(abs(self.p[i][j])*rt(R(A.rcaps[i][k][j])/P)*P))
                          for j,v in enumerate(wt[i],k)]
            if k<=5:
                pairs+=rt(sum(q*q for q in wt[0])*sum(q*q for q in wt[1]))/P**2
            C=fmpz_mat(a.tolist())*fmpz_mat(wt).transpose()
            for j,row in enumerate(C.tolist(),k):
                for i,q in enumerate(row):
                    add[i][j]+=int(q)**2
        C=fmpz_mat(H.tolist())*fmpz_mat(w).transpose()
        for j,(a,b) in enumerate(C.tolist()):
            out[0][j]=cap(R(int(a)),rt(add[0][j]))/P**2
            out[1][j]=cap(R(int(b)),rt(add[1][j]))/P**2
        self.caps=out
        self.pairs=pairs+rt(sq(r[0][6:])*sq(r[1][6:]))

if __name__=="__main__":
    a=BoundInputs()
    t=R(".0536")
    now=monotonic()
    s=Shift(t,a)
    show("M and scalar",monotonic()-now)
    s.projected(a)
    show("projected",monotonic()-now)
    s.cumulative()
    show("cumulative",monotonic()-now)
    w=[[abs(x)*rt(y) for x,y in zip(u,row)] for u,row in zip(s.p,a.rem[1])]
    s.schur(w)
    show("Schur",monotonic()-now)
    s.residual(a,w)
    show("residual",monotonic()-now)
    for j in (0,1):
        show("branch",j,"leaks",s.leak[M][j],s.leak[N][j])
        show("scalar",*s.s[j][:5])
        show("perp",*map(rt,s.zz[j][:5]))
        show("mixed",*s.yy[j][:5])
        show("caps",*s.caps[j][:5])
