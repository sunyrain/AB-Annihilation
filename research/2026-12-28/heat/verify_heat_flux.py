#!/usr/bin/env python3
"""Scalar checks for Heat-Flux.tex. Python 3.12 and python-flint 0.9.0.

Run python -B verify_heat_flux.py with assertions enabled.
Jiangjie Qiu. OpenAI Codex assisted with derivations and checks. CC BY 4.0.
The mathematical identities and particle-limit inputs require separate review.
"""
from flint import arb as R, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec=160
one=R(1)
pi=R.pi()
eps=R("1e-5")
p=one+eps
K=11*one/4
D=15*one/8
Dmin=one
r=7*one/15
delta=7*one/4
q=8*one/3


def show(x):
    return x.str(10)


def heat_powers():
    # w=e^(-sqrt(1+|x|^2)/2), -2w <= Delta w <= w/4.
    for a,C in [(-one,one/4),(q,3*one/4)]:
        lo=C-abs(a)*r/2
        hi=C+abs(a)*r/2
        gap=1-C-abs(a-2)*r/2
        assert lo>0 and gap>0
        lap=((1-lo)/4).max(2*(hi-1))
        cost=hi+lap+a*(a-1)*r*r/(16*gap)
        if a<0:
            # h=sqrt(w) and integral exp(-b |x|)=12 pi^2/b^4.
            assert 12*pi*pi*2**4<44**2
            initial=4*12*pi*pi*4**4/(1-one/8)
        else:
            initial=4**q*(3+1/(1-one/(2*q)))
        trace=initial*(1+2*D*cost).exp()/(Dmin*lo)
        if a<0:
            assert trace<3*10**9
            assert 2*44*2*3*10**9<10**12
            print("PASS inverse trace bound",show(trace),"small charge exponent 1/2")
        else:
            assert trace<2*10**8
            assert trace**(1/q)<1500
            print("PASS positive trace bound",show(trace),"exponent 8/3")
    s=3*one/8
    weight=s.exp()*(1+2/((s/2).exp()-1))**4
    assert weight<4*10**4
    assert 1500*R(128).sqrt()*4*R(128)**(p/2)*weight.sqrt()<10**9
    print("PASS mixed norm")


def resampling():
    # Bound for U-U' by conditional Poincare, including both species.
    assert 1/(4*pi*pi*(one/32-one/128))<2
    assert 8*11==22*4
    # (R-1)_+^2/22 >= R^2/25 + R^2/1024 - 1.
    c=one/22-one/25-one/1024
    assert c>0 and 1/(22**2*c)<1
    assert 8*one.exp()*(1024*pi)**2<10**9
    assert 8*10**9+10**6<10**12
    assert (R(10**12)**(one/8))*2<1000
    # Nondimensional coefficients in the two completed squares.
    assert delta<2 and (K*K+1).sqrt()<R("2.93")
    assert 64-K>61
    assert 3*one/4-(3*one/2)**2/5>1/(K+1)
    assert one/2-one/5>1/(K+1)
    margin=1/(K+1)-R("2.93")**2/61-R("5.86")/61
    assert margin>R(".029")
    assert 7*one/11+delta/2+R(2).sqrt()+R("2.93")/61<3
    assert 3*one/2+R(2).sqrt()+R("2.93")/61<3
    assert margin*120**2>3*120+1
    assert 2*(2*120+1)==482
    assert (one/128)**2/(4*(one/512-one/600))<R(2).log()
    assert 2*R(2).sqrt()*32*(482+2*120)<10**5
    # 1/600=1/720+1/3600
    assert (3*one/5+2/R(32).sqrt())*22+1<22
    assert 8*32**(p/2)<50
    assert 720*25<=2400*9 and 125*8+720<300*8
    assert 8*sum(2**(p*j) for j in range(6)).sqrt()<400
    assert (1+(3600*pi).sqrt())**4<2*10**8
    assert 10**5*2*10**8*(2*10**12+400+50)<10**30
    assert 10**30*R(-300).exp()<one/2
    print("PASS four-field product and tilted absorption",show(margin))


def moments():
    # Early kernel at [1,2] with starts below 1/8.
    assert 16*11==44*4 and 50-44==6
    assert (one/6).exp()/(2*pi*(7*one/8).sqrt())<1
    assert (1+(100*pi).sqrt())**4<10**6
    assert 5000**2>=1250*600
    assert (2*R(10**11))**eps<2 and 3*eps<one/2
    assert R(10**6)**(one/32)<2
    assert 16*81*5000**4*R(10**11)**(-15*one/8)<R(".01")
    assert 11*4<3*15
    assert 4*10**6*(2*10**11)**2+8*81*5000**4*1000<2*10**29
    assert 61*R(10).log()+7+21*R(2).log()<1250
    assert 2**7*2**(-R(20)*32)<one/2
    assert 2*10**30*32**7<10**42
    assert 42*2*R(16)/45<30 and 42*R(4)/15<12 and 42*R(8)/15<23
    print("PASS moment transfer to 3, 8/3 and 4")


def inverse():
    # The separate inverse estimate for a candidate total.
    m=4
    A=m+1
    for rho,cap in [(one/3,one/4),(r,69*one/100)]:
        den=1-rho*rho*(1+3*(A-2*one/3)**2/(8*A))
        factor=(m*rho*rho/4)*(3*one/2+rho*rho/(4*A*(3*A*one/2-1)))/den
        assert den>0 and factor<cap
        print("PASS candidate inverse fourth power",show(factor))
    assert 5*one/8<507*one/800 and 2*one/5<138*one/169
    assert 5*one/4*(1-2**(-one/5))<one/6
    assert (4*pi)**2*(one/4).exp()*(1+2*D)**2<10**5


def derivative():
    c=14*one/5
    assert r*D/(c-D)<19*one/20
    assert 20*R(2).sqrt()*21**2<2*10**4
    assert 4*(one/8).exp()*(22*pi)**2<3*10**4
    assert 10*R(3*10**4).sqrt()<2000 and (120*2000)**2<10**12
    assert R(10**12)**(2*one/3)*R(10**5)**(one/3)<10**10
    assert R(10**10)**(3*one/32)<10 and R(10)**(one/8)<2
    assert 63*one/64>R(".98")
    assert R(".99")-3*one/171>R(".97")
    assert R(".96")*R(".97")**2/(4*c*(2+one/64))>one/25
    assert R(".02")/(16*c)>one/2500 and R(".02")*4/(8*c)<R(".01")
    assert R(".01").exp()*(1+(2500*pi).sqrt())**4<10**8
    assert 1/(1-2**(-one/128+eps/2))<200
    assert 2*10**4*2*10**8*64*200*10**9*10**12<10**42
    print("PASS derivative and exterior localization")


def spectrum():
    assert 42*R(10).log()+850-171**2*one/25<-200
    assert 1100**2>100*2400
    assert 54*R(10).log()-1100**2*one/2400<-200
    assert 4*R(-200).exp()/(1-4*R(-600).exp())<R("1e-20")
    assert (1-R("1e-4"))**(-2)*R("1.001")<R("1.01")
    assert (1-R("1e-4"))**(-2)*1001*R("1e-40")<R("1e-8")
    print("PASS projected support at radii 171 and 1101")


def source():
    m=4
    n=120
    size=500
    grid=[]
    for i in range(-n,n+1):
        if i:
            t=3*R(i)/40
            alpha=1/t.tanh()-1/t
            x=t/(1-(-2*t).exp())
            y=t/((2*t).exp()-1)
        else:
            x=y=one/2
            alpha=R(0)
        gamma=(1+alpha)*y/((1-alpha)*x)
        intercept=2*y/(1-alpha)
        assert x>0 and y>0 and -1<alpha<1
        cut=one if alpha>=-2*one/3 else 5*one/6
        if i==-n:
            assert cut<1
            x=R(0)
        if grid:
            assert grid[-1][0]<x
        grid.append((x,gamma,intercept,cut))
    b,nu,eta,lam=map(R,(".92","1.33",".025","3.5"))
    fmax=R(".09")
    bounds=[]
    for j in range(size+1):
        z=2*R(j)/size
        top=R(0)
        for f in (R(0),fmax):
            for i,(x,g,w,d) in enumerate(grid):
                lo=x*z
                if i==2*n:
                    hi=None
                    g,w=R(0),R(0)
                else:
                    hi=grid[i+1][0]*z
                a=g-2+nu+(1-b)**2/eta
                t=p+2*f*(nu-1+g-b*(1-b)/eta)-d*w*z
                u=f*(p+lam-2*w*z)+(nu+b*b/eta)*f*f
                def val(y):
                    return (a*y+t)*y+u
                top=top.max(val(lo))
                if hi is not None:
                    top=top.max(val(hi))
                if a<0:
                    vertex=-t/(2*a)
                    if not(vertex<lo or (hi is not None and vertex>hi)):
                        top=top.max(val(vertex))
                else:
                    assert a>0 and hi is not None
        bounds.append(top)
    assert bounds[-1].is_zero()
    for i in range(size-1,-1,-1):
        bounds[i]=bounds[i].max(bounds[i+1])
    assert bounds[0]<R(".86")
    slopes=[]
    factors=[(2/(2*R(j)/size+eps))**m for j in range(1,size+1)]
    for i in range(201):
        B=R(i)/2000
        z=R(0)
        for v,d in zip(bounds[:-1],factors):
            z=z.max(v-B*d)
        slopes.append((z,B))
    mesh=4096
    charge=R(".000001")
    for j in range(1,mesh+1):
        x=R(j)/mesh
        up=slopes[0][0]
        if j<mesh:
            avg=(1+507*R(j)/(800*(mesh-j)))**(138*one/169)
            for intercept,B in slopes[1:]:
                up=up.min(intercept+B*avg)
        charge+=up*x**(lam-2)/mesh
    assert charge<R(".089")<fmax
    print("PASS",len(grid)*2*(size+1),"quadratic intervals,",len(slopes),
          "affine bounds,",mesh,"time cells")
    print("PASS peak",show(bounds[0]),"heat sum",show(charge))


def rare():
    nu,eta,f=R("1.94"),R(".01"),R(".01")
    a=2-nu
    b=p+2*(nu-1)*f
    c=(p+1)*f+(nu+1/eta)*f*f
    assert c+b**2/(4*a)<5 and 2*280*f>5
    assert 40*a>b and -a*400+20*b+c<0
    assert 2+eta+5/f**2<10**5
    assert 10**6*R(600).sqrt()<3*10**7
    assert 4*(one/4).exp()<6 and 1/(32*K)>one/100
    assert 200*12*(10**5+800)<10**9
    assert 1+16*2**p<100 and (1+(100*pi).sqrt())**4<2*10**5
    assert 5*10**9*R(3*10**7)**(one/3)*2*10**5*100*10**30<10**50
    assert 50*R(10).log()-850*one/6<-10*R(10).log()
    print("PASS high-strength cost below 1e-10")


def match_bound():
    # z*log correction kept in the matching test below.
    assert 1-one/4+one/18-one/96>R(".795")
    assert sum(one/(j*j) for j in range(1,21))+one/20<R("1.65")
    tail=R(-16).exp()/16
    for j in range(32,512):
        l,h=R(j)/32,R(j+1)/32
        tail+=((-l).exp()-(-h).exp())/l
    assert tail<R(".224")
    print("PASS tail integral",show(tail))


def compare(name,b,nu,eta,V,E,h,L):
    b,nu,eta,V,E,h=map(R,(b,nu,eta,V,E,h))
    k=(1+(2*b*delta-E*delta**2)/V).sqrt()
    alpha=(p*(1+b*delta/V)/k-1)/2
    assert k>1 and 0<alpha<1 and 0<h<R(".0001")
    z=2*k*h
    log=(1+1/z).log()
    I=log-R(".795")+z*log+R(".224")+R("1.65")*alpha/(1-alpha)
    gap=1/alpha-1/(1-eps/2)-I
    assert gap>R(".05")
    assert k*(2-eps)-eps-p*b*delta/V-(k*k-1)*h>2
    loss=V*2**eps*h*h*L**4/64
    tiny=loss*R("1e-8")+R("1e-10")
    ac=nu-V-R("1.01")*loss-8*tiny
    pc=E-eta-2*tiny
    assert pc>R(".00019")
    if name=="moderate":
        assert loss<R(".033366") and ac>R(".00630")
    else:
        assert loss<R(".015705") and ac>R(".02413")
    print("PASS",name,"matching gap",show(gap),"loss",show(loss),
          "A and P margins",show(ac),show(pc))


if __name__=="__main__":
    heat_powers()
    resampling()
    moments()
    inverse()
    derivative()
    spectrum()
    source()
    rare()
    match_bound()
    compare("moderate",".92","1.33",".025","1.29",".0252",".000044",171)
    compare("high","1","1.94",".01","1.90",".0102",".00000060",1101)
    print("PASS all scalar checks on 1 <= K <= 11/4")
