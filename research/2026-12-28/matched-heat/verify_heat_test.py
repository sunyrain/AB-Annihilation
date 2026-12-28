"""Finite representatives for Matched-Heat.tex. Run with Python and python-flint.

All inequalities that certify a root use Arb outward enclosures. The Newton
search only chooses a center. Decimal approximations in the log are descriptive.
No PDE, random sample or quadrature is needed.
"""
from math import factorial
from flint import arb as R,arb_mat as M,ctx
ctx.prec=316
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
one=R(1)

def form(s,N,ls,m=1,base=2):
    # Bilinear rows for the residual paired with V (d=0) or V' (d=1).
    q=one/s
    C=s+q
    r=R(base)
    w=-(s-q)/N
    cols=[(R(x),1) for x in ls]
    rowids=[(j,d) for j in range(m+1) for d in (0,1)]
    # For the mode u^k exp(-l u) return (power, coefficient) pairs
    # of the residual polynomial before the common exponential.
    def res(l,k):
        return [(k-1,k*(k+1)),(k,(k+1)*(C-2*l)),(k+1,(l-q)*(l-s))]
    def L(v,n):
        return factorial(n)/v**(n+1)
    def J(v,n):
        if n==0:
            return ((s-q)/(v+q)).log1p()
        # Stable divided difference
        a,b=1/(v+q),1/(v+s)
        return factorial(n-1)*(s-q)*a*b*sum(a**(n-1-i)*b**i for i in range(n))
    def starred(col,row):
        l,k=col
        j,d=row
        ans=R(0)
        for p,v in res(l,k):
            if p<0:continue
            t=p+j+1
            ans+=v*(J(l,t) if d==0 else l*J(l,t)-t*J(l,t-1))
        return ans
    def pair(c1,c2,row):
        l,k=c1; u,t=c2
        j,d=row
        ans=R(0)
        for p,v in res(l,k):
            if p<0:continue
            h=p+j+1+t
            ans+=v*(L(l+u,h) if d==0 else t*L(l+u,h-1)-u*L(l+u,h))
        return ans
    # Sum cutoff-cutoff terms over geometric diagonals l-i.
    def sum_ij(row):
        j,d=row
        ans=R(0)
        for ell in range(1-N,N):
            rat=r**ell
            i0,i1=max(1,1-ell),min(N,N-ell)
            def total(h):
                if h==0:return i1-i0+1
                z=r**h
                return (z**i0-z**(i1+1))/(1-z)
            a,b,c=[total(d-j-i) for i in (1,2,3)]
            ans+=(-rat)**d*((C*b-2*a)*L(1+rat,j+1)+(a-C*b+c)*L(1+rat,j+2))
        return ans
    cut=[(r**i,0) for i in range(1,N+1)]
    b=[];A=[];B=[]
    for row in rowids:
        g=sum_ij(row)
        if N<=24:
            assert g.overlaps(sum(pair(v,z,row) for v in cut for z in cut))
        b.append([w*sum(starred(v,row) for v in cut)+w*w*g])
        A.append([starred(c,row)+w*sum(pair(c,v,row)+pair(v,c,row) for v in cut) for c in cols])
        B.append(M([[pair(c,f,row) for f in cols] for c in cols]))
    return M(b),M(A),B


def evalf(x,b,A,B):
    f=b+A*x+M([[(x.transpose()*v*x)[0,0]] for v in B])
    df=A+M([((v+v.transpose())*x).entries() for v in B])
    return f,df

def rowsum(Q):
    bound=R(0)
    for i in range(Q.nrows()):
        z=sum(abs(Q[i,j]) for j in range(Q.ncols()))
        bound=bound.max(z)
    return bound


def certify(s,N,ls,m):
    assert len(ls)==2*(m+1)
    data=form(R(s),N,ls,m)
    x=M(len(ls),1)
    for _ in range(10):
        f,df=evalf(x,*data)
        x=(x-df.solve(f)).mid()
    f,df=evalf(x,*data)
    assert not df.det().contains(0)
    inv=df.inv()
    b=rowsum(inv*f)
    M0=R(0)
    for Q in data[2]:
        M0=M0.max(sum(abs(v) for v in Q.entries()))
    C=rowsum(inv)*M0
    rad=one/(10**15)
    assert b<one/(10**30)
    assert b+C*rad**2<rad and 2*C*rad<1
    print('K=%d, N=%d, jet through order %d, correction rates:'%(s*s,N,2*m+1),
          ', '.join('%.5g'%float(v) for v in ls))
    print('  Newton center (rounded):',', '.join('%.14g'%float(v) for v in x.entries()))
    print('  ||inverse times defect||_infinity <=',b.str(9))
    print('  quadratic bound C <=',C.str(9))
    print('  Lipschitz bound on radius 1e-15 <=',(2*C*rad).str(9))
    print('  PASS strict contraction and self-map')


def main():
    print('Arb precision:',ctx.prec,'bits')
    form(R(3),16,[one/8,one/2,2,8],1)
    print('PASS grouped sums overlap direct sums (N=16, four rows)')
    certify(3,256,[one/2,2],0)
    certify(12,720,[one/8,one/2,2,8],1)


if __name__=='__main__':
    main()
