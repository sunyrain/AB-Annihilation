"""Independent physical-time tests of the mixed orthogonal projection.

The direct integrator never calls the projection quadrature. The comparison
checks complete (untruncated spatial degree) two-time formulas against the
projection and its Cauchy remainder. Small-order tests do not certify the
other rows. The proof in the paper and verify.py cover all rows.
"""
from math import comb, factorial
from fractions import Fraction
from flint import arb as A, acb as Z, ctx
from time import monotonic

if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec=144
one=A(1)
pi=A.pi()
mu=(2/pi).sqrt()
order=400
rho=A(11)/10
pairs=((2,1),(2,3),(4,3))
start=monotonic()

def show(*x):
    print(*(v.str(12) if isinstance(v,A) else v for v in x),flush=True)

def legendre():
    nodes=[]
    for i in range(order):
        u,w=A.legendre_p_root(order,i,weight=True)
        x=(1+u)/2
        v=x**4
        b=2*A(2).sqrt()*x**3/((1+v)*(1+v).sqrt())
        nodes.append((x,v,w/2,b))
    return nodes

def determinant(s,z,n,m,l):
    a=(n-l)/(1+s)
    b=(m-l)/(1+z)
    c=l/(1+s*z)
    k=a*b+c*(a+z*b)
    d=1+(a+z*c)*(1-s)+(b+c)*(1-z)+k*(1-s)*(1-z)
    return c,k,d

def ellipse():
    # Cover a rectangle containing the complete ellipse in one variable,
    # and the real unit interval in the other. Only one variable at a time
    # is needed in the tensor Gauss-Legendre estimate.
    jmax=96
    X=[]
    Y=[]
    for j in range(jmax):
        x=A(2*j+1,1)/(2*jmax)
        X.append(x**4)
        u=(x-A(".5"))*(rho+1/rho)/2+A(".5")
        z=Z(u,A(0,1)*(rho-1/rho)/4)
        assert abs(z)<A("1.1")
        Y.append(z**4)
    for x in X:
        for y in Y:
            assert (1+y).real>A(".5") and (1+x*y).real>A(".5")
            for s,z in ((x,y),(y,x)):
                for n,m in pairs:
                    for l in range(1,min(n,m)+1):
                        c,k,d=determinant(s,z,n,m,l)
                        assert abs(c)<8 and abs(k)<240 and d.real>A(".25"),(s,z,n,m,l,c,k,d)
                for n in range(1,5):
                    assert (1+n*(1-s)/(1+s)).real>A(".25")
    # Each of b_x,b_y,b_xy has modulus <12. |z|<1.1^4<2.
    assert 2*A(2).sqrt()*A("1.1")**3/A(".5")**A("1.5")<12
    sup=12**7*12*(3*240*4**3+10*8**2*4**4)
    # Includes the full double Jacobian and the single integrals.
    err=8*sup*rho**(-2*order)/(1-1/rho)
    assert err<A("1e-15")
    show("Direct ellipse error",err)
    return A(0,A("1e-15"))

def physical():
    ball=ellipse()
    nodes=legendre()
    rows={}
    for n in range(1,5):
        ans=A(0)
        for x,s,w,b in nodes:
            a=n/(1+s)
            d=1+a*(1-s)
            ans+=6*w*b**n*a/(d*d*d.sqrt())
        rows[n]=ans+ball
    keys=[(n,m,l) for n,m in pairs for l in range(1,min(n,m)+1)]
    H={key:A(0) for key in keys}
    for x,s,p,bx in nodes:
        for y,z,q,by in nodes:
            bxy=2*A(2).sqrt()*(x*y)**3/((1+s*z)*(1+s*z).sqrt())
            for n,m,l in keys:
                c,k,d=determinant(s,z,n,m,l)
                # Forward time s=x^4 and backward time t=y^(-4).
                # z=y^4 cancels the backward Jacobian factor 1/z.
                H[n,m,l]+=12*p*q*bx**(n-l)*by**(m-l)*bxy**l*(3*k*d+5*z*c*c)/(d**3*d.sqrt())
    H={key:t+ball for key,t in H.items()}
    for n,m in pairs:H[n,m,0]=rows[n]*rows[m]
    return rows,H

def scalar_sign_test():
    # Integrate signed monomials on the half line.
    polys=[[1],[0,1]]
    for i in range(1,26):
        a,b=[0]+polys[-1],polys[-2]
        for j,v in enumerate(b):a[j]-=i*v
        polys.append(a)
    for i in range(25):
        for j in range(25):
            value=0
            for u,a in enumerate(polys[i]):
                for v,b in enumerate(polys[j]):
                    if (u+v)%2:
                        h=(u+v-1)//2
                        value+=a*b*2**h*factorial(h)
            true=value*mu/A(factorial(i)*factorial(j)).sqrt()
            assert true.overlaps(rp.sign_matrix(i,j))
    show("PASS on 625 sign entries from integer polynomials.")
    # A tempting stronger point-evaluation bound without compensating for
    # exp(-x^2) versus exp(-x^2/2) fails already at degree one.
    x=A(1)/20
    ratio=(-x*x/2).exp()*(1+x*x)
    assert ratio>1 and ratio<(x*x/2).exp()
    show("Failed uncorrected degree-one density ratio at x=1/20",ratio)

def compare(rows,H):
    rp.ellipse()
    data,table=rp.project(4,22,4)
    for i,j in rows.items():
        assert j.overlaps(data[i][2]),(i,j,data[i][2])
        show("Direct I",i,j)
    grams=dict(rp.gram(table,4))
    rem={n:data[n][1]-sum(g[n-1,n-1] for g in grams.values()) for n in range(1,5)}
    assert all(t>0 for t in rem.values())
    for n,m in pairs:
        for k in range(1,min(n,m)+1):
            a=rp.coeff(n)*rp.coeff(m)*A(comb(n,k)*comb(m,k)).sqrt()
            true=a*sum((-1)**(k-l)*comb(k,l)*H[n,m,l] for l in range(k+1))
            approx=grams[k][n-1,m-1]
            bound=(rem[n]*rem[m]).sqrt()
            assert abs(true-approx)<bound
            show("Mixed n m k, physical, projected, absolute discrepancy, bound",
                 n,m,k,true,approx,abs(true-approx),bound)
    scalar_sign_test()
    show("PASS independent low-order physical-time checks in",round(monotonic()-start,1),"s")

if __name__=="__main__":
    rows,H=physical()
    import rank_projection as rp
    compare(rows,H)
