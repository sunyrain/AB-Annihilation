#!/usr/bin/env python3
"""Check scalar inequalities for the critical entrance at ratio 7/3.

Requires python-flint. Run python -B verify_critical.py with assertions enabled.
The Gaussian, analytic, and particle-limit arguments are mathematical inputs.
Jiangjie Qiu. OpenAI Codex assisted with derivation and verification.
Working supplement for independent review. CC BY 4.0.
"""
from flint import arb as R, ctx

if not __debug__:
    raise RuntimeError("Do not use -O")
ctx.prec = 160
O = R(1)
PI = R.pi()
P = O+R("1e-5")
K = 7*O/3
D = 5*O/3
DEL = 4*O/3
RATIO = 2*O/5
R0 = R("1e-5")


def upper(v, step):
    # A reporting helper only. All assertions below use the full intervals.
    return str(v.str(step))


def profile():
    m = 6
    ratio = RATIO
    den = 1-ratio**2*(1+3*R(m+1)/8)
    assert den > 0
    completion = (m*ratio**2/4)*(R("1.5")+(1+ratio)/(m+1))/den
    assert completion < 1
    assert 7*O/6*(1-2**(-O/7)) < O/8
    assert R(300) > 2*R(2)**6
    print("PASS sixth inverse and two-sample power mean",upper(completion,9))


def support_grid(n):
    rows=[]
    for j in range(-n,n+1):
        v=R(j)/n
        w=R(2).sqrt()*(R(2).sqrt()*v).atan()
        scale=(1+2*v*v).sqrt()
        x=(1+v)*w.exp()/(2*scale)
        y=(1-v)*(-w).exp()/(2*scale)
        gamma=(-2*w).exp()
        intercept=(-w).exp()/scale
        assert (y+gamma*x-intercept).contains(0)
        if rows:
            assert rows[-1][0]<x
        rows.append((x,gamma,intercept, O if 4*j>=-3*n else 7*O/8))
    return rows


def quote_table():
    nu,eta,b,lam=R("1.4"),R(".02"),R(".94"),R("2.5")
    fmax=R(".07")
    n=80
    grid=support_grid(n)
    size=500
    vals=[]
    for j in range(size+1):
        z=2*R(j)/size
        top=R(0)
        for f in (R(0),fmax):
            for i,(x,g,r,d) in enumerate(grid):
                lo=x*z
                if i==2*n:
                    hi=None
                    g,r=R(0),R(0)
                else:
                    hi=grid[i+1][0]*z
                a=g-(2-nu)+(1-b)**2/eta
                a1=P+2*f*(nu-1+g-b*(1-b)/eta)-d*r*z
                a0=f*(P+lam-2*r*z)+(nu+b*b/eta)*f*f
                def val(t):
                    return (a*t+a1)*t+a0
                top=top.max(val(lo))
                if hi is not None:
                    top=top.max(val(hi))
                if a<0:
                    apex=-a1/(2*a)
                    if not(apex<lo or (hi is not None and apex>hi)):
                        top=top.max(val(apex))
                else:
                    assert a>0 and hi is not None
        vals.append(top)
    assert vals[-1].is_zero()
    for j in range(size-1,-1,-1):
        vals[j]=vals[j].max(vals[j+1])
    slopes=[]
    factors=[(2/(2*R(j)/size+R0))**6 for j in range(1,size+1)]
    for i in range(101):
        s=R(i)/2000
        z=R(0)
        for b0,r0 in zip(vals[:-1],factors):
            z=z.max(b0-s*r0)
        slopes.append((z,s))
    cost=R("1e-6")
    mesh=4096
    for j in range(1,mesh+1):
        x=R(j)/mesh
        up=slopes[0][0]
        if j<mesh:
            factor=1+3*R(j)/(4*(mesh-j))
            for intercept,s in slopes[1:]:
                up=up.min(intercept+s*factor)
        cost+=up*x.sqrt()/mesh
    assert vals[0]<R(".729")
    print("source maximum",upper(vals[0],10),"heat integral",upper(cost,10))
    assert cost<R(".063431")<fmax
    print("PASS",2*(2*n+1)*(size+1),"quadratic intervals,",len(slopes),
          "heat majorants,",mesh,"integration cells")


def gaussian():
    """Two Gaussian comparison in the switching-density estimate."""
    zmax=32
    steps=2000
    coeff,eta,c=R(20000),R("1.185"),R("4.67")
    for d in (O,K):
        for i in range(zmax*steps):
            left,right=R(i)/steps,R(i+1)/steps
            pos=c-2*d+(d-eta)*(left if d>eta else right)
            signed=c-2*d/3+(d/3-eta)*left/3
            exp=(2*(left if signed<0 else right)/3).exp()
            assert coeff*pos > signed*exp
        b0=2*d/3-c+(eta-d/3)*zmax/3
        assert b0>0
        if d>eta:
            assert c-2*d+(d-eta)*zmax>0
        else:
            assert b0>2*d-c+(eta-d)*zmax
            assert (eta-d/3)/3>eta-d and (2*R(zmax)/3).exp()>coeff
    assert 3*coeff.log()/2<15
    print("PASS",2*zmax*steps,"two-Gaussian intervals and two tails")


def retained():
    delay,H,tau,eps=O/64,O/8,O/2**17,R("1e-10")
    d=R("2e-6")
    h=d*d/512
    lower=2*K-2
    assert (4*PI*(H+2+4))**-2*(-O/16).exp()*(H/(H+2))**lower>R("1e-8")
    assert delay+R("1e-4")<O/32
    u=delay*3/4+tau
    assert 3*(H/4+delay*3/4)>H
    child=(H/4/(H/4+u))**lower*9/20000
    child*=(H/(3*(H/4+u)))**2*(-(15/H).sqrt()/2).exp()
    assert child>R("1e-7")
    assert (4*PI*H)**2*(1/(4*(H-K*(delay+tau)))).exp()<50
    assert 9*(delay-eps+h)>H and 512//16==32
    assert 20000*(-64*O/3).exp()<O/2
    mass=(4*PI/512)**2/2*(h/(h+delay))**lower*(9*O/20000)**2
    mass*=(H/(9*(h+delay)))**2*(-(15/H).sqrt()).exp()
    assert mass>R("1e-49")
    assert 4*(2*d*d/eps).exp()<5 and 5*(1+K)**2<60
    assert 2*7*60 == 3*280 and 300**2>280*240
    assert 480+3*60==660
    assert 2*d*R(5).sqrt()/eps.sqrt()+(K*R(60).sqrt()+D)/2<11
    assert 2*(660+4)+11**2<1500
    bad=16*(D*(eps+tau)/PI).sqrt()+RATIO**2+1500*eps/(R("1.5")*tau)+R(".001")
    assert 50*2000==10**(54-49)  # discarded U mass at most 1/2000
    assert bad<R(".22")<10**(-R(61)/100)
    assert 10**(R(123)/100)<20
    print("PASS shifted lower transport, retained fraction",upper(mass,8))
    print("PASS discarded volume",upper(bad,9),"small charge exponent 1/101")


def spectral_setup():
    # A switching kernel in [1/32,2] from a time before 1/128.
    assert 1/(4*PI**2*(O/32-O/128))<2
    # (R-1)_+^2/19 >= R^2/24 + R^2/1024 - 1
    aa=O/19-O/24-O/1024
    assert aa>0 and 1/(19**2*aa)<1
    assert 8*O.exp()*(1024*PI)**2<10**9
    assert 25*O/(36*24)>O/36
    assert O/72-O/80>O/10000 and 80*101<10000
    assert 4*R(10**9).sqrt()+200<10**7
    theta=(1+1/R(2).sqrt())/2
    margin=R(".5")-4*theta**2/7
    assert margin>R(".083") and 2*(4-4*O/7)*theta>4
    assert (K*K+1).sqrt()<R("2.54") and 512-K>509
    coeff=R(".083")-R("2.54")**2/509-2*R("2.54")/509
    assert coeff>R(".059")
    # forcing cost from the two completed squares, then the tilted forcing.
    assert 4*O/7+2*O/3+R(2).sqrt()+R("2.54")/509<3
    assert R(".059")*100**2>300+1
    assert 2*(2*100+1)==402
    assert (O/1024)**2/(4*(O/4096-O/4500))<R(2).log()
    assert 2*R(2).sqrt()*32*(402+2*100)<10**5
    print("PASS weighted adjoint, margin",upper(coeff,8))


def mixed():
    assert R(213)**(6*O/40)<R("2.25")
    assert ((1-9*O/10)*11)>1
    # kernel bound in the large cutoff cylinder.
    assert (512*O/6/(4*PI**2)).sqrt()<2
    # (R-4)_+^2/38 >= R^2/50 - 2
    assert (4*O/38)**2/(O/38-O/50)<2
    assert 2*R(2).exp()<20
    assert (1+(100*PI).sqrt())**4<2*10**5
    assert 20*512*8*2*10**5*2<10**12
    for a,c in ((O/20,1),(11*O/20,2)):
        b=40*O/39
        assert a*b<1 and c*(2**(1-a*b)/(1-a*b))**(1/b)<100
    assert 11*10**8*10**12<10**24
    assert R(512)**(R0/2)<2 and 8*32**(P/2)<50
    assert 16*sum(2**(P*j) for j in range(6)).sqrt()<400
    assert 2*4500*36<400000
    assert (1+(9000*PI).sqrt())**4<10**9
    assert 10**5*10**9*(2*10**27+400+50)<10**50
    assert 10**50*R(-300).exp()<O/2
    print("PASS mixed norms and relative recursion")

def moments():
    # p >= 32, J=5000 p, 10^11 p^3 <= M < 2*10^11 p^3
    assert 5000**2 == 1250*20000
    assert (2*R(10**11))**R0<2 and 3*R0<R(".5")
    assert R(10**6)**(O/32)<2
    # M^epsilon <= 2 sqrt(p).  M^(4/p-2) <= M^(-15/8).
    assert R(16)*81*5000**4*(R(10**11)**(-15*O/8))<R(".01")
    assert R("5.5")-3*15*O/8<0
    assert 4*10**6*(2*10**11)**2+8*81*5000**4*1000<2*10**29
    assert 81*R(10).log()+7+21*R(2).log()<1250
    assert 2**7*2**(-R(20)*32)<O/2
    assert 2*10**30*32**7<10**42
    assert 42*2*R(16)/45<30 and 42*R(4)/75<3
    print("PASS high moment loop, B32/B2 < 1e42, B3^2/B2^2 < 1e30")


def derivative():
    # Damped forward L2 estimate for arbitrary initial data in L2.
    c=12*O/5
    assert (RATIO*D/(c-D)-10*O/11).contains(0)
    assert 11*R(2).sqrt()*21**2<10**4
    assert 4*R(".125").exp()*(19*PI)**2<2*10**4
    assert 10*R(2*10**4).sqrt()<10**4
    assert (4*PI)**2*R(".25").exp()*(1+2*D)<10**5
    assert R(10**12)**(3*O/4)*R(10**5)**(O/4)<10**11
    assert R(10**11)**(O/40)<2
    # 1/8 subdivisions of [v,2v].  L>=1100.
    assert R(".99")-3*O/1100>R(".98")
    assert R(".94")*R(".98")**2/(4*c*R("2.25"))>O/25
    assert R(".02")/(16*c)>O/2000 and R(".02")*4/(8*c)<R(".01")
    assert 77*O/80>R(".96")
    assert 2*(1+(2000*PI).sqrt())**4<10**8
    exponent=O/2+7*O/160+19*O/40-1
    assert (1-2**(-exponent+R0/2))**(-1)<100
    assert 10**4*2*10**8*8*100*10**24*10**3<10**49
    print("PASS exterior Cameron-Martin cost and scale summation")


def tails():
    # Bootstrap of the error outside the first projected ball.
    assert R(50)*R(10).log()+42000-1100**2*O/25<-200
    assert 13000**2>100*400000
    assert 54*R(10).log()-13000**2*O/400000<-200
    assert 4*R(-200).exp()/(1-4*R(-600).exp())<R("1e-20")
    assert (1-R("1e-6"))**(-2)*R("1.001")<R("1.01")
    assert (1-R("1e-6"))**(-2)*1001*R("1e-40")<R("1e-8")
    print("PASS support estimates at radii 1100 and 13001")


def high_strength():
    nu,eta,f=R("1.94"),R(".01"),R(".01")
    A=2-nu
    B=P+2*(nu-1)*f
    C=(P+1)*f+(nu+1/eta)*f*f
    assert C+B**2/(4*A)<5 and 2*280*f>5
    assert 40*A>B and -A*400+20*B+C<0
    assert 2+eta+5/f**2<10**5
    assert 2*22*R(600)**(O/101)<100
    assert 4*R(".125").exp()<5 and 1/(32*K)>O/100
    assert 200*10*(10**5+800)<10**9
    assert 1+16*2**P<100 and (1+(100*PI).sqrt())**4<2*10**5
    assert 5*10**9*5*2*10**5*100*10**30<10**49
    assert 49*R(10).log()-42000*O/303<-10*R(10).log()
    print("PASS high-strength exceptional-set cost < 1e-10")


def time_test(name,b,nu,eta,V,E,h,L):
    b,nu,eta,V,E,h=map(R,(b,nu,eta,V,E,h))
    k=(1+(2*b*DEL-E*DEL**2)/V).sqrt()
    q=(P*(1+b*DEL/V)/k-1)/2
    assert k>1 and q>0 and q<1
    z=2*k*h
    assert 0<h<R("1e-6")
    log=(1+1/z).log()
    I=log-R(".75")+z*log+R(-1).exp()+2*q/(1-q)
    gap=1/q-1/(1-R0/2)-I
    assert gap>R(".03")
    assert k*(2-R0)-R0-P*b*DEL/V-(k*k-1)*h>2
    penalty=V*2**P*h*h*L**4/64
    tiny=penalty*R("1e-8")+R("1e-10")
    marginA=nu-V-R("1.01")*penalty-8*tiny
    marginP=E-eta-2*tiny
    assert marginA>R(".01") and marginP>R(".00019")
    if name=="moderate":
        assert penalty<R(".028878") and marginA>R(".01083")
    else:
        assert penalty<R(".003325") and marginA>R(".03664")
    print("PASS",name,"join gap",upper(gap,8),"spectral cost",upper(penalty,8),
          "A and P margins",upper(marginA,8),upper(marginP,8))


if __name__=="__main__":
    profile()
    gaussian()
    retained()
    spectral_setup()
    mixed()
    moments()
    derivative()
    tails()
    high_strength()
    quote_table()
    time_test("moderate",".94","1.4",".02","1.36",".0202","6.8e-7",1101)
    time_test("high","1","1.94",".01","1.9",".0102","1.4e-9",13001)
    print("PASS all scalar tests for 2 <= K <= 7/3")
