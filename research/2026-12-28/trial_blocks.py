"""Rotationally invariant quadratic crossing test and certified clipped moments.

The real one-noise Fourier coordinate of multi-index a carries phase (-i)^|a|.
The Fischer inner product on a!^-1/2 times the monomials is Euclidean.
"""
from rank_projection import *
from math import factorial

def raw_spectrum(table,D):
    N=max(table)
    B={(d,j):ZERO for d in range(1,D+1) for j in range(d+1)}
    for n in range(2,N+1,2):
        z=-coeff(n)*R(comb(n,2)).sqrt()*hz(n-2)
        A=table[n][2]
        for d in range(1,D+1):
            w=[(2**s)*t for s,t in enumerate(A[d-1])]
            for j in range(d+1):
                B[d,j]+=z*w[0]
                w=[u+v for u,v in zip(w,w[1:])]
    return B

def blocks(B,D):
    # Coefficients of (|x|^2+|y|^2)^(d-c) (x dot y)^c.
    H={}
    for d in range(1,D+1):
        for c in range(d+1):
            H[d,c]=sum(
              B[d,j]*sum((-1)**(c-t)*comb(j,t)*comb(d-j,c-t)
                         for t in range(max(0,c-d+j),min(c,j)+1))
              /(factorial(j)*factorial(d-j))
              for j in range(d+1)) * ((-1)**d)*2**c / (R(2).sqrt()*4**d)
    result={}
    for l in range(D+1):
        # Remove the X coordinate from each argument. Degree zero, p=0,
        # is forbidden; when l=0 this also removes p=D.
        idx=range(1,D) if l==0 else range(0,D-l+1)
        w=[4**p*factorial(p)**2*rising_half(2*l+3,p) for p in range(D+1)]
        def entry(p,q):
            d=l+p+q
            if d>D:return ZERO
            val=ZERO
            for j in range(min(p,q)+1):
                c=l+2*j
                val+=H[d,c]*comb(d-c,p-j)*factorial(c)/w[j]
            return val*(w[p]*w[q]).sqrt()
        result[l]=arb_mat([[entry(p,q) for p in idx] for q in idx])
    return result

def tr(A):
    return sum(A[i,i] for i in range(A.nrows()))

def identity(n):
    return arb_mat([[int(i==j) for i in range(n)] for j in range(n)])

def posdef(A):
    # Sylvester criterion, with a check of symmetry by interval overlap.
    assert A.overlaps(A.transpose())
    return all(arb_mat([[A[i,j] for i in range(m)] for j in range(m)]).det()>0
               for m in range(1,A.nrows()+1))

def moments(block,m):
    cumul=[ZERO]*7
    trace=ZERO
    for l,A in block.items():
        trace+=(2*l+1)*tr(A)
        T=A
        for j in range(2,7):
            T=T*A
            cumul[j]+=(2*l+1)*tr(T)*2**(j-1)*factorial(j-1)
    cumul[1]=m
    mom=[ONE]
    for n in range(1,7):
        mom.append(sum(comb(n-1,j-1)*cumul[j]*mom[n-j] for j in range(1,n+1)))
    return mom,cumul,trace

def tilt(block,m,trace,t,a,u):
    # Largest (smallest) eigenvalue in the l=1 block clears a of the
    # same sign. A negative determinant of aI-M (M-aI) proves existence.
    assert t*a>0
    G=block[1]
    assert ((identity(G.nrows())*a-G)*(1 if t>0 else -1)).det()<0
    value=(t*(m-trace-u)).exp()
    for l,H in block.items():
        test=identity(H.nrows())-H*(2*t)
        assert posdef(test),(t,l)
        value/=test.det().sqrt()**(2*l+1)
    density=MU/(2*R(1).exp().sqrt())*(1-2*t*a)/abs(a)
    assert density>0
    return [value*density*factorial(j)/abs(t)**(j+1) for j in range(7)]

def test(block,m,upper,hi_t="7.4",lo_t="-12.5",a_pos=".062",a_neg="-.030"):
    mom,cumul,trace=moments(block,m)
    out("variance, trace",cumul[2],trace)
    out("uncut moments",*mom[1:])
    M=R(upper)
    pos=tilt(block,m,trace,R(hi_t),R(a_pos),M)
    neg=tilt(block,m,trace,R(lo_t),R(a_neg),ZERO)
    out("tails L1 L2",pos[1],pos[2].sqrt(),neg[1],neg[2].sqrt())
    err=(pos[2]+neg[2]).sqrt()
    lo=[ONE]
    hi=[ONE]
    for n in range(1,7):
        lo.append(mom[n]-sum(comb(n,j)*M**(n-j)*pos[j] for j in range(1,n+1))
                  -(neg[n] if n%2==0 else ZERO))
        hi.append(mom[n]+(neg[n] if n%2==1 else ZERO))
    out("clipping",M,err)
    out("lower",*lo[1:])
    out("upper",*hi[1:])
    return mom,cumul,lo,hi,err

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--N",type=int,default=128)
    parser.add_argument("--D",type=int,default=12)
    args=parser.parse_args()
    data,table=project(args.N,args.D,2)
    B=raw_spectrum(table,args.D)
    blk=blocks(B,args.D)
    for l,T in blk.items():out("degree",l,"variance",2*(2*l+1)*tr(T*T))
    test(blk,MU*R(".83768"),"1.8")
