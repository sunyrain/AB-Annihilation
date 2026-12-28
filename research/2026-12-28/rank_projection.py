"""Finite Fourier-Hermite projection for three-dimensional two-species annihilation.

A row has total Wiener order n. The spatial Fourier Hermite order is 2*d.
All arithmetic used for enclosures is python-flint 0.9.0 (Arb).
The I_n and J_n kernels are from J. Qiu, Version 2, Appendix B,
https://doi.org/10.5281/zenodo.25314881 (CC BY 4.0).
The disintegration, projection and quadrature bounds are new here.
"""
from math import comb
from functools import lru_cache
from flint import arb as R, acb, arb_mat, ctx
from argparse import ArgumentParser
from time import monotonic

if not __debug__:
    raise RuntimeError("Run without -O, -OO or PYTHONOPTIMIZE")
ctx.prec=384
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

def integrate(n,D):
    assert 1<=n<=MAX_N and 1<=D<=MAX_D
    eps=(-1)**n
    E=[[ZERO]*(D+1) for j in range(D+1)]
    corr=ZERO
    for v,step,c in nodes():
        den=1+n*v
        t=c*n*step**(n-1)/(den*den*den.sqrt())
        lam=(1+eps*v)/den
        if eps<0:
            a=den/(1+n)
            corr+=t*a*(1+4*a-8*a*a)/3
        else:
            a=den/(n*(1+v))
            rt=a.sqrt()
            corr+=t*a*(1+2*rt)/(3*(1+rt)**2)
        E[0][0]+=t
        left=right=t
        for j in range(1,D+1):
            left*=lam
            right*=v
            E[j][0]+=left
            E[0][j]+=right
    error=R(0,EPS)
    corr+=error
    E[0][0]+=error
    for j in range(1,D+1):
        E[j][0]+=error
        E[0][j]+=error
        for i in range(1,D+1):
            E[j][i]=(E[j-1][i-1]+eps*E[j-1][i]-E[j][i-1])/n
    I=E[0][0]
    assert I>0 and (I+corr-I*I)>0
    return I,corr,E

def channels(n,D,E):
    eps=(-1)**n
    # J entries of fixed spatial order 2d, parallel degree 2j.
    return [[(eps**d)*((-eps)**s)*(E[s][d]-2*s*E[s][d-1]/(3*n))
             for s in range(d+1)] for d in range(1,D+1)]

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

def project(N,D,K):
    assert N%2==0 and 1<=K<=2*D and N<=MAX_N
    table={}
    for i in range(1,N+1):
        I,C,E=integrate(i,D)
        table[i]=(I,C,channels(i,D,E))
        if i%64==0:out("Integrated rows",i)
    data={}
    for i,(I,C,_) in table.items():
        v=coeff(i)**2*(I+C-I*I)
        a=coeff(i)*(i%2-I)
        data[i]=(a,v,I,C)
    return data,table

def gram(table,K):
    # Finite maps G_k giving the full mixed Gram for exact active count k.
    N=len(table)
    prev=[]
    for k in range(1,K+1):
        M=arb_mat([vectors(table[n][2],k) for n in range(1,N+1)])
        H=M*M.transpose()
        prev.append(H)
        A=H
        for j in range(1,k):
            A+=prev[j-1]*((-1)**(k-j)*comb(k,j))
        scale=[coeff(n)*R(comb(n,k)).sqrt() for n in range(1,N+1)]
        G=arb_mat([[A[i,j]*scale[i]*scale[j] for j in range(N)] for i in range(N)])
        yield k,G

def preliminary(N,D,K):
    t0=monotonic()
    ellipse()
    data,table=project(N,D,K)
    rem={n:u[1] for n,u in data.items()}
    traces=[ZERO,ZERO,ZERO]
    for k,G in gram(table,K):
        for n in range(1,N+1):
            rem[n]-=G[n-1,n-1]
            assert rem[n]>0,(n,k,rem[n])
        for z in range(3):
            der=int(z==2)
            odd=int(z==1)
            if k%2!=(odd+der)%2:
                continue
            vec=arb_mat([[hz(n-k-der)*(R(n-k).sqrt() if der else 1)
                 if n>=k+der and n%2==odd else ZERO for n in range(1,N+1)]])
            traces[z]+=(vec*G*vec.transpose())[0,0]
        out("active",k,"partial squared traces",*traces)
    out("Residual fractions",*[rem[i]/data[i][1] for i in [1,2,3,4,10,N]])
    out("time",round(monotonic()-t0,2))

if __name__=="__main__":
    parser=ArgumentParser()
    for name,value in (("N",64),("D",10),("K",8)):
        parser.add_argument("--"+name,type=int,default=value)
    args=parser.parse_args()
    preliminary(args.N,args.D,args.K)
