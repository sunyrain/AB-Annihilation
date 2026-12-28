"""A reproducible interval certificate for the 28 December 2026 working note.

Run "python -B verify.py" with python-flint 0.9.0.  The full run reconstructs
all new integral and Gram data. For a quick check of the final inequalities
only, use --budget. A previously established rectangle for B is one named
input. Separate columns do not require that rectangle.
"""
from rank_projection import *
import trace_mixed as tm
import trial_blocks as tb
from fractions import Fraction

N,D,K=1024,22,12
sqrt=lambda x: R(x).sqrt()
q=3/sqrt(8)
m=R(".83811")*MU
cm=R(".00018")*MU
M=R(3)/2
t=R(9)/20
Alo,Ahi=R(".243941"),R(".245027")
Blo,Bhi=R("-.064016"),R("-.061911")
Bdir=R("-.066157")
Q,residue,cap1,cap2,Tail=map(R,[".04137738",".00061419",".025069",".039138",".000110474"])
Wlo,Whi=R(".03910257"),R(".03910258")
P0,V1,PV,TY=map(R,[".80009",".80968",".96415",".206594"])
dscalar,dperp=R(".05977"),R("1.99793")
dP,dXX,dV,dS=map(R,["1.16677","1.11688",".52320","1.19003"])
defect,hJ,hI=map(R,["1.59393","2.35173","1.83662"])
Pnorm,Ynorm,SPmean=map(R,[".42386",".57610",".20424"])
var,eta=R(".00488654"),R(".00907669")
l1,l2,l3,l5=map(R,[".6684436",".4853859",".3805712",".2910551"])
u1,u2,u3,u4,u5,u6=map(R,[".6687778",".4862824",".3827598",".3260955",".3011432",".3019600"])
# Lower bounds on the norms of orthogonal projections of SY.
lowSY={1:".37776",3:".44923",5:".47587",7:".49065",11:".50732",15:".51686",
       23:".52786",31:".53428",47:".54176",63:".54616",95:".55133",127:".55439"}
weights=[179,163,122,102,85,71,60,50,42,35,30,25,20]

def certify():
    print("Inputs to the new computation: the v2 kernels, v3 inequalities,"
          " and, only for the B interval using it, the v2 small mixed rectangle.")
    A,B,table,params,q2,pv,norms,sy,sp,bdir,ds,dp=tm.measure(N,D,K)
    assert ds<dscalar and dp<dperp
    assert A[0]>Alo and A[1]<Ahi and B[0]>Blo and B[1]<Bhi and bdir>Bdir
    assert q2>Wlo and q2<Whi and pv<PV
    assert all(x<y for x,y in zip(params[0],(Q,residue,cap1,cap2,Tail,TY)))
    assert params[1][-1]<P0 and params[2][-1]<V1
    assert all(x<y for x,y in zip(norms,(dP,dXX,dV,dS,defect,hJ,hI,Pnorm,Ynorm)))
    assert norms[-1]>SPmean
    assert all(sy[i]>R(y) for i,y in lowSY.items())
    blk=tb.blocks(tb.raw_spectrum(table,D),D)
    mom,cumul,lo,hi,err=tb.test(blk,m,"1.5",hi_t="7.5")
    assert q2.overlaps(cumul[2])
    variance=mom[4]-2*M*mom[3]+M**2*mom[2]-(mom[2]-M*mom[1])**2
    out("uncut quadratic variance",variance)
    assert variance<var and mom[2]<M*mom[1]
    assert err<eta
    assert all(i>j for i,j in zip(lo[1:],(l1,l2,l3)))
    assert lo[5]>l5
    assert all(i<j for i,j in zip(hi[1:],(u1,u2,u3,u4,u5,u6)))
    print("PASS on all newly computed inputs.")

dm=sqrt(cm**2+TY**2)
e0=sqrt(cm**2+(sqrt(Q-Wlo+residue)+sqrt(cap2*Tail))**2)
e=e0+eta
em=(m+cm-l1).max(u1-m)
gamma=(m*m+Wlo)/2-sqrt(Whi*cap1*Tail)-e0*eta-eta**2/2
Gamma=(m*m+Whi)/2+m*cm+sqrt(Whi*cap1*Tail)+e0*eta
KZ=sqrt((u2-l1*l1)/3)
HH=sqrt(MU*u3/3)
H2=sqrt(MU*((u3-l1**3)/3).min((u3-l1*l2)/2-(2*(l2-u1*u1))**R("1.5")/12))
JE=sqrt(2*sqrt(MU*KZ)*H2*sqrt(PI/2))
beta=u3/3-M*l2/2+M*e**2+M*Gamma+e*sqrt(var)+em*(M*u1-l2)

def sbound(r):
    # Weighted Cauchy with cumulative lower bounds on SY and upper bounds
    # on the concentration of the band-limited P.
    assert len(weights)==len(lowSY)+1
    w=list(map(R,weights))
    a=Ynorm**2/w[-1]
    b=w[-1]
    for (i,lo),f,g in zip(lowSY.items(),w,w[1:]):
        assert f>=g>0
        a-=R(lo)**2*(1/g-1/f)
        b+=((r*M)**2/2).exp()*MU*M*r*(f-g)*sum(central(j) for j in range(i//2+1))
    return sqrt(a*b).min(Ynorm)

def costs(r):
    assert 0<r and q*r<1 and r*M<R(".1")
    assert 4*R(21)/1024/(1-r*r)<R(".085")
    assert M*l1>u2 and M*(1-r)>2*t and M*(1-r)/2>t*r
    assert m*MU<1
    pos=(1-r*r*M*M/2)*l3/6-r*u3/3-e*sqrt(u4)/2-2*sqrt(u4)*dXX*(r*M)**R("1.5")/(7*sqrt(3*MU))
    assert pos>0
    w=Ynorm/(1-q*r)
    def U(x):
        linear=M*(l2/2-Gamma)+x*l2-(1-r)*u3/3
        z=beta+x*x*u1-2*x*Gamma+r*linear.max(ZERO)
        assert z>0
        return sqrt(z+r*r*M**3*V1**2/3)+dXX*r**R("1.5")*M**2/sqrt(12*MU)
    a,b=U(ZERO),U(t)
    # The second-order displacement of V cancels against the first
    # displacement of P with the very same parabolic crossing profile.
    A0=l3/6
    A1=A0-u4/(12*M)
    A2=A0-u4/(4*M)+l5/(10*M**2)
    assert A1>0 and A2>0
    vF=u5/20
    lF=(A0**2+3*A1**2+5*A2**2)/M
    assert 0<lF<vF
    c1=sqrt(r/MU)*(dscalar*sqrt(vF)+dperp*sqrt(vF-lF)+(dP+dXX)*sqrt(vF)*r*r*M*M/2)
    c1+=r*sqrt(2*Ahi*u6)/6
    c2=q*dm*JE+dm*sqrt(hJ)*HH*sqrt(r)
    c2+=sqrt(r)*H2*(m*dS+q*dV)/MU+r*u2*(m*MU*hI+dV*sqrt(hJ))/2
    # The mixed term sees only the negative half of the crossing band.
    yband=sqrt(MU*M*r/2)*(sqrt(2*Ahi)+r*M*(1+V1)/sqrt(3)+dXX*(r*M)**R("1.5")/sqrt(12*MU))
    Fnorm=a*sqrt(2*MU*r)+r*q*w
    h=((sbound(r)+yband)/2+q*Fnorm).min(q*w)
    mixed=b*b+2*b*sqrt(r/(2*MU))*h+r*(q*w)**2/(2*MU)
    c3=mixed/(2*t)+t/2*(sqrt(KZ)+u1*sqrt(defect*MU*r/2))**2
    c4=dP*sqrt(r/MU)*(M**R("1.5")*e/sqrt(3)+sqrt(u5)*r/2*sqrt(R(2)/15))
    c4+=r*M**2*PV**2/8+2*r*M**2*dP*sqrt(r*M/MU)*V1/5
    c4+=dXX*r**R("1.5")*M**R("2.5")/sqrt(3*MU)*(2*P0/5+dP*sqrt(r*M/MU)/3)
    band=sqrt(MU*M*r)*(P0+dP*sqrt(r*M/(2*MU)))
    eP=SPmean-sqrt(2*MU*r*u1)*band
    first=2*sqrt(u5)*dXX*sqrt(r/(3*MU))/5+r*sqrt(2*Ahi*u6)/6
    assert eP>0 and gamma-r*(first+u2/2)>0
    c5=(sqrt(Pnorm**2-eP**2)*a*sqrt(2*MU*r)+Pnorm*r*q*w+band*sbound(r))/(sqrt(2)*MU)
    c5+=Pnorm*q*w*r/(2*MU)
    return c1,c2,c3,c4,c5

def round_up(x,scale=10**6):
    return int((x*scale).ceil().unique_fmpz())

def endpoints():
    out("A,B, kappa outward",Alo,Ahi,Blo,Bhi,Alo+Blo,Ahi+Bhi)
    out("dm e0 e em gamma Gamma",dm,e0,e,em,gamma,Gamma)
    out("KZ H H2 JE beta",KZ,HH,H2,JE,beta)
    g=-round_up(-gamma)
    print("gamma lower in millionths",g)
    for n in [100,75,57,50,40,36,32,30,29,28,27,26,25,24,23,22,21,20]:
        r=ONE/n
        C=costs(r)
        upper=[round_up(x) for x in C]
        gap=Fraction(g-64016,10**6)-Fraction(5,32)-Fraction(sum(upper),10**6*n)-Fraction(85,1000*n*n)
        direct=gap-Fraction(66157-64016,10**6)
        assert gamma+Blo-R(5)/32-r*sum(C)-R(".085")*r*r>R(gap.numerator)/gap.denominator
        if n==25:assert gap>Fraction(16,10**5)
        if n==27:assert direct>Fraction(47,10**5)
        if n==24:
            assert gap<0 and gamma+Blo-R(5)/32-r*sum(C)-R(".085")*r*r<0
        if n==26:
            assert direct<0 and gamma+Bdir-R(5)/32-r*sum(C)-R(".085")*r*r<0
        print("n",n,*upper,sum(upper),"lower",gap,"floor in millionths",gap*10**6//1,direct*10**6//1)
    print("PASS endpoint inequalities and outward rounding.")

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--budget",action="store_true",help="Check only the rounded inputs and endpoint algebra")
    args=parser.parse_args()
    if not args.budget:
        certify()
    else:
        print("Budget only. No reconstruction of the integral inputs on this run.")
    endpoints()
