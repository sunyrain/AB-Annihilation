"""Interval audit of the four-dimensional strong-noise curvature.

Run with python-flint 0.9.0 and assertions enabled. The default uses the three
stored tensor quadratures. --sum accepts a fresh output from either implementation.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod
from pathlib import Path

from flint import acb, arb, arb_mat, ctx

ctx.prec = 120
PI = arb.pi()
MU = (2 / PI).sqrt()
T = 10**14
R = 2048
F_CUT = 1024
J0 = arb(9463)/10000
DEG = 224
RECTANGLES = ((1,111,2,28,184), (113,255,2,6,148), (1,7,30,224,148))
M, N = 111, 28
SCALES = (arb(1)/4, arb(1)/2, arb(1), arb(2))
ERR = arb(0, arb("1e-15"))


@cache
def b(n):
    return arb(comb(2*n,n))/4**n


@cache
def a(n):
    j = (n-1)//2
    return (-1)**j*MU*(b(j)/((2*j+1)*(1 if n%2 else n))).sqrt()


@cache
def sign(i,j):
    if (i+j)%2 == 0:
        return arb(0)
    if j%2:
        return sign(j,i)
    l,h = (i-1)//2,j//2
    return MU*(-1)**(l+h)*(i*b(l)*b(h)).sqrt()/(i-j)


def nodes():
    for j in range(DEG):
        z,w = arb.legendre_p_root(DEG,j,weight=True)
        t = (1+z)/2
        yield t**3, w*3*t*t/2


def moments(rule):
    # I, the even second moments and upper bounds for the odd second moments.
    I = [arb(0)]*(R+1)
    J = I.copy()
    star = I.copy()
    c = [arb(0)]+[3*((arb(T)*(n+1)).log()-arb(11)/6) for n in range(1,R+1)]
    for z,wt in rule:
        U = 1-z*z
        F = wt*(1+z)*2
        B = 10/(9-z)
        for n in range(1,R+1):
            v = 1+n*z
            H = n*F/(v**3)
            I[n] += H
            if n%2:
                x = v/(n+1)
                J[n] += H*(1-x)*(1+x*(arb(3)/2+x*(3+c[n]*x)))
            else:
                J[n] += H*(1+v/(2*n*(1+z)))
                if n<=128:
                    u = n-1+B
                    star[n] += 4*F*B*B*u/(5*(1+z*u)**3)
            F *= U
    radial = [arb(0)]*129
    V,C = [arb(0)]*(R+1),[arb(0)]*(R+1)
    gamma = arb(80)/81
    for n in range(1,R+1):
        I[n] += ERR
        J[n] += ERR
        if n%2:
            I[n] += arb(-5/(arb(T)*n*n),5/(arb(T)*n*n))
        V[n] = (a(n)**2*(J[n]-I[n]**2)).upper()
        assert V[n]>0
        C[n] = a(n)*(n%2-I[n])
        if n%2==0 and n<=128:
            radial[n] = a(n)*arb(n).sqrt()*(gamma*I[n]-star[n]+ERR)/(1-gamma**2).sqrt()
            assert V[n]>radial[n]**2
    weighted = sum(i*a(i)**2*J[i] for i in range(2,R+1,2))
    weighted += arb(".52")*(1+arb(2)/R)/arb(R).sqrt()
    print("weighted full response at most",weighted)
    assert weighted<arb("1.15")<arb("1.1")**2
    assert I[2]>arb(".94")
    return I,C,V,radial


def weights(ell):
    return range(4)


def projections(rule):
    # Entries of the quadratic test matrices. Index 2 corresponds to time one.
    keys = [(j,k) for j in range(4) for k in range(j,4)]
    F = {}
    for j,k in keys:
        orders = range(5)
        sums = [arb(0)]*5
        for z,wt in rule:
            B = [2/(1+l+(l-1)*z) for l in SCALES]
            H = (SCALES[j]*SCALES[k]).sqrt()*B[j]*B[k]
            U = 1-z*z
            mul = z*(1+z)*H
            step = U*U
            P = wt*(1+z)*U*H*H
            t = B[j]+B[k]
            for n in range(F_CUT):
                L = z*t
                inv = 1/(1+L)
                x = P*b(n)*inv**3
                if len(orders)==5:
                    sums[0] -= 2*t*x
                x *= (1+z)*H*inv
                sums[1] += x*(1-2*L)
                if len(orders)==5:
                    y = mul*inv
                    for ell in range(2,5):
                        x *= y
                        sums[ell] += x*(ell-2*L)
                t += 2
                P *= step
        for ell in orders:
            F[ell,j,k]=F[ell,k,j]=sums[ell]+100*ERR
    return F


def matrix_bound(F):
    # The series beyond R. For ell=0 the subtraction comes before estimation.
    n = arb(F_CUT)
    log = (2*n+1).log()+1
    scale = b(F_CUT)/(n-1)
    G = [arb(0)]*5
    G[1] = scale*arb("1.1")*(arb(11)/8+arb(".501")*log+arb("1.5")/n)
    for ell in range(2,5):
        G[ell] = scale*arb("1.1")/((ell+1)*2**ell*n**(ell-2))
    # (q+2)*(10+8q)^2/81 = (200+420q+288q^2+64q^3)/81
    G[0] = scale*arb("1.1")/324*(200*log+420+288+128)
    assert (arb(17)**2/(8*F_CUT)).exp()<arb("1.1")
    def entry(ell,j,k):
        val = F[ell,j,k]
        if not ell:
            g = arb(8)/9
            val += g*g*F[0,2,2]-2*g*F[0,1,2]
        return val+arb(0,G[ell].upper())
    def gram(ell,j,k):
        u,v = SCALES[j],SCALES[k]
        val = (2*(u*v).sqrt()/(u+v))**(ell+2)
        return val if ell else val-(arb(8)/9)**2
    gain,var,coefficients = arb(0),arb(0),arb(0)
    for ell in range(5):
        ix = weights(ell) if ell else (1,)
        S = arb_mat([[gram(ell,j,k) for j in ix] for k in ix])
        E = arb_mat([[entry(ell,j,k) for j in ix] for k in ix])
        C = S.inv()*E*S.inv()
        # Round an approximate optimizer to a rational matrix. Every matrix
        # gives a valid trial, so rounding needs no directed error estimate.
        def trial(j,k):
            return arb(round(float((C[j,k]+C[k,j]).mid())*500000))/1000000
        C = arb_mat([[trial(j,k) for j in range(len(ix))] for k in range(len(ix))])
        coefficients += (ell+1)**2*sum(abs(C[j,k]) for j in range(len(ix)) for k in range(len(ix)))
        var += (ell+1)**2*sum((C*S*C*S)[j,j] for j in range(len(ix)))/PI
        D = 2*C*E-C*S*C*S
        value = (ell+1)**2*sum(D[j,j] for j in range(len(ix)))/(2*PI)
        print("quadratic contribution",ell,value)
        gain += value
    print("trial variance",var,"coefficient norm",coefficients)
    assert var<arb(".037") and coefficients<100
    assert MU**2*J0**2+var<arb(".8")**2
    assert MU*J0+arb(755).root(6)*var.sqrt()<2
    return gain


def series(power):
    # Sum over one parity above R of n^(-power/2).
    assert power>2
    return arb(R).sqrt()**(2-power)/(power-2)


def high(odd,parallel,weighted=False):
    n = arb(R)
    beta = arb(".35")
    assert (2*(n+1).log()+10/(T*n))/n.sqrt()<beta
    exp = (1/(4*(n-1))).exp()
    assert exp*(1+3*(n+1).log()/n+6*(T*(n+1)).log()/n)+10/(T*n)<2
    c = arb(".51") if odd else arb(".52")
    assert (2/PI)**arb("1.5")*((n+2)/n)**2<c
    p = (3 if odd else 5)-(2 if weighted else 0)
    if parallel:
        return c*beta**2*series(p+2)
    return c*(beta*series(p+1)+(2 if odd else 1)*series(p+2))


def conditional(I,V,radial,gain):
    n = R//2
    J = sum(b(j)*I[2*j+2]/(2*j+2) for j in range(n))
    low = J+b(n)*(1-arb(2* n+3).log()/(n+1))
    top = J+b(n)*(1+arb(1)/(2*n+2))
    weighted = sum(i*V[i] for i in range(2,R+1,2))+high(False,False,True)
    saved = sum(i*radial[i]**2 for i in range(2,129,2))
    y2 = sum((a(i)*I[i])**2+V[i] for i in range(2,R+1,2))+high(False,True)+high(False,False)
    assert y2<arb(".66")**2
    lower,upper = (2*J0*low-J0**2)/PI+gain,top**2/PI+(weighted-saved)/2
    assert low>arb(".94631") and top<arb(".94646")
    assert weighted<arb(".25633") and saved>arb(".18773")
    print("conditional J between",low,top)
    print("weighted variance at most",weighted,"radial removal at least",saved)
    print("conditional contribution between",lower,upper)
    return lower.lower(),upper.upper()


def scalar_loss(C,idx,target):
    lost = sum(C[i]**2 for i in idx)
    lost -= sum(sum(sign(i,j)*C[i] for i in idx)**2 for j in range(target+1))
    return lost.upper().sqrt()


def orthogonal_loss(V,idx,target,radial):
    # For each perpendicular degree the Gram matrix of the omitted component
    # has entries delta_ij minus the finite inner product below.
    z = {i:(V[i]-(radial[i]**2 if radial is not None else 0)).upper().sqrt() for i in idx}
    score = {i:z[i] if i>target else arb(0) for i in idx}
    extra = arb(0)
    for k in range(1,min(target,idx[-1])+1):
        active = [i for i in idx if i>=k]
        for i in active:
            row = arb(0)
            for j in active:
                g = (i==j)*1-sum(sign(i-k,h)*sign(j-k,h) for h in range((i-k+1)%2,target-k+1,2))
                row += abs(g)*z[j]
                if k==1 and radial is not None:
                    extra += g*radial[i]*radial[j]
            score[i] = max(score[i].upper(),row.upper())
    return (extra+sum(z[i]*score[i] for i in idx)).upper().sqrt()


def truncation(C,V,radial):
    cost = arb(0)
    for par in (True,False):
        def loss(lo,hi,target):
            idx = range(lo,hi+1,2)
            if par:
                return scalar_loss(C,idx,target)
            return orthogonal_loss(V,idx,target,radial if lo%2==0 else None)
        def tail(first):
            return (sum(C[i]**2 if par else V[i] for i in range(first,R+1,2))
                    +high(first%2,par)).upper().sqrt()
        terms = [loss(1,7,224)*tail(226),loss(9,M,N)*tail(N+2),
                 loss(2,6,255)*tail(257),loss(8,N,M)*tail(M+2),
                 tail(M+2)*tail(N+2)]
        print("projection errors / mu",par,*[str((t/MU).str(7)) for t in terms])
        assert sum(terms)/MU<arb(".000499" if par else ".002981")
        cost += sum(terms)/MU
    print("truncation cost at most",cost)
    assert cost<arb(".00348")
    return cost.upper()


def ellipses():
    # One-variable Bernstein ellipses for [0,1]. Conjugation covers the other half.
    slices = 32768
    for j in range(slices):
        sn,cs = (PI*arb(2*j+1,1)/(2*slices)).sin_cos()
        e = acb(cs,sn)
        for num in (118,125,130):
            rho = arb(num)/100
            u = (2+rho*e+e.conjugate()/rho)/4
            assert abs(u)<arb("1.02") and abs(1-u)<arb("1.02")
            if num==118:
                v = u**3
                assert abs(v)<arb("1.03") and v.real>arb("-.0002")
                assert abs(1-v*v)<arb("1.001")
                for l in (*SCALES,arb(4)/5):
                    t = 2/(1+l+(l-1)*v)
                    assert (v*t).real>arb("-.002")
                    assert abs(t)<5 and abs(t)*l.sqrt()<3
            else:
                v = u**3*(4-3*u)
                assert abs(v)<arb("1.013") and abs(1-v*v)<arb("1.008")
                assert v.real>(arb("-.004") if num==130 else arb("-.0018"))
    rho = arb("1.18")
    assert 1-max(2*F_CUT,R)*arb(".0002")-arb(".004")>arb(".55")
    assert 4*arb("2.03")**5*arb("1.001")**2048*3**12*arb("1.03")**3*5000/arb(".55")**7<10**15
    assert 4*10**15*rho**(-2*DEG)/(1-1/rho)<arb("1e-15")
    assert sum(b(n) for n in range(F_CUT))<100
    for m0,m1,n0,n1,L in RECTANGLES:
        delta = arb(".004") if m1==M else arb(".0018")
        h = min(m1,n1)
        A = 1-delta*max(m1,n1)
        c = 1-delta-h*(2*delta/A+arb(".013"))
        assert A>0 and c*A>arb("2.013")/16
        assert m1*n1+h*(m1+n1)*arb("2.03")<40000
        assert h*h*arb("2.03")**2<3300
    assert arb("2.013")/arb(".996")<arb("2.03")
    assert arb("2.013")**2*arb("1.008")**261*arb(".996")**(-56)*14**2*2*16**3*(2*40000+3*3300*16)<10**14
    print("PASS univariate and tensor ellipse bounds")


def double_factorial(i):
    return prod(range(i,0,-2))


def coefficient(m,n,k):
    top = double_factorial(m-2)*double_factorial(n-3)*double_factorial(m+n-2*k-2)
    return Fraction(top,factorial(m-k)*factorial(n-k)*factorial(k))


def quadrature(path,C):
    vals = path.read_text(encoding="ascii").strip().splitlines()
    assert len(vals)==len(RECTANGLES)
    total,shift,err = arb(0),arb(0),arb(0)
    for (m0,m1,n0,n1,L),val in zip(RECTANGLES,vals):
        x = arb(val)
        assert x.rad()<arb("1e-8")
        rho = arb("1.3") if m1==M else arb("1.25")
        norm = Fraction(0)
        for m in range(m0,m1+1,2):
            for n in range(n0,n1+1,2):
                norm += sum(coefficient(m,n,k) for k in range(min(m,n)+1))
                shift += a(m)*C[n]*sign(m,n)/MU
        bound = 5*10**17 if m1==M else 10**5
        assert norm<bound
        err += 8*10**14*bound*rho**(-2*L)/(1-1/rho)
        total += x
    assert err<arb("2e-8")
    finite = 2/PI*(total+arb(0,err.upper()))+shift
    assert arb("-.028582710")<total<arb("-.028582709")
    assert arb("-.03072036")<shift<arb("-.03072035")
    assert arb("-.048917")<finite<arb("-.048916")
    print("tensor sum before 2/pi",total,"analytical allowance",err)
    print("sign shift",shift,"finite mixed projection",finite)
    return finite


def explicit_radius():
    assert arb(".79")<MU<arb(".8")
    assert arb(8)/arb(2).exp()<arb("1.1")
    assert arb(".94646")**2/PI<arb(".285138")
    assert 1/arb(1).exp()<arb(".37")
    assert arb(10**14).log()<33
    assert 16*(1+arb(T).log())/arb(T).sqrt()<1
    assert 50*arb(2).sqrt()/(MU*(1-arb(1)/T)*arb(T).sqrt())<arb("1e-5")
    assert 8*PI*(arb(5)/4).sqrt()*2000<10**5
    assert (1+(16*PI).sqrt())**4<10**4
    assert (1+(3000*PI).sqrt())**4<10**8
    n = arb(".037")
    l6 = MU*J0+arb(755).root(6)*n.sqrt()
    assert l6<2
    iz = MU*J0+((n.sqrt()+(15*n**3).sqrt()/arb(".12"))*PI/10).sqrt()
    assert iz<arb("1.2")
    assert 2*MU*arb("1.1")*iz<arb("2.2")
    r = arb("1e-6")
    lam = r*arb("1e-18")
    eps = arb("1e-42")
    L = (2-arb(".37")*lam.log()).sqrt()
    H = -(lam*eps).log()
    # Every quantity tested at the upper end increases with r in this range.
    assert 4*10**9*arb("1e-18")*r+arb(".66")<arb(".67")*(1-r*L-10**9*lam)
    assert arb(".67")*L+5*10**9*arb("1e-18")<arb(".68")*L
    assert 1+arb(".67")*r<2
    gamma = arb("1.1")*r*H
    assert gamma<1
    near = 36*eps.root(6)
    loss = (gamma*arb(".32")+r*(20-4*r.log())
            +100*lam.sqrt()+5*10**9*arb("1e-18")/MU
            +(arb("2.2")*arb("1.1")*H*r+arb(".68")*r*L**2)/MU
            +2*(arb(".67")+arb(".66"))*near/MU)
    assert loss<arb(".00065")
    assert arb(".2509")-loss-arb(".25")-r**2>arb(".0002")
    theta = arb(1)/4
    skew = theta*(MU*arb(".94")*theta**2/2-arb(105).sqrt()*arb(".66")*theta**4/24)
    assert skew>arb(".0051")
    assert skew-r*(theta*arb(".68")*L+theta**2*arb(".67")**2/2)>arb(".005")
    print("PASS comparison cost at |r| <= 1e-6",loss)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sum",type=Path,default=Path(__file__).with_name("curvature")/"sum.txt")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Please enable Python assertions.")
    ellipses()
    explicit_radius()
    rule = list(nodes())
    I,C,V,r = moments(rule)
    cost = truncation(C,V,r)
    low,top = conditional(I,V,r,matrix_bound(projections(rule)))
    finite = quadrature(args.sum,C)
    lower,upper = finite-cost-arb("1e-5"),finite+cost+arb("1e-5")
    print("trial lower, slice upper",low,top)
    assert low>arb(".30339") and top<arb(".31944")
    assert lower>arb("-.05245") and upper<arb("-.0453")
    assert low+lower>arb(".2509") and top+upper<arb(".2742")
    print("PASS mixed term enclosed by",lower,upper)
    print("PASS 0.2509 < kappa_4 < 0.2742",low+lower,top+upper)


if __name__=="__main__":
    main()
