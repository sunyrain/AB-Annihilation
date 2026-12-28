"""Explicit local slope bounds. No files or networks are read.

This supplementary calculation assumes the outward input bounds in
J. Qiu, A common Fourier-Hermite projection and a crossing estimate for
three-dimensional two-species annihilation, 28 December 2026.
Recompute those inputs with the companion verify.py, not this script.
"""
from math import comb, prod
from flint import arb as R, ctx
if not __debug__:
    raise RuntimeError("Keep Python assertions enabled")
ctx.prec=192
one=R(1)
pi=R.pi()
def sq(x): return R(x).sqrt()
def cube(x): return R(x)**(one/3)
mu=sq(2/pi)
q=3/sq(8)
p,y,s=map(R,(".42386",".57610",".20424"))
p0,v1,dP,dV,dd=map(R,(".80009",".80968","1.16677",".52320","1.11688"))
A=R(".245027")
alpha=sq(2*A)
err,em,gamma=R(".064906"),R(".000416"),R(".242264")
P=sq(1+p*p-2*s)
B1=R("-.064016")
B2=R("-.066157")
M=R("1.5")
tau=R("2.125")
m=R(52)
z=R(43)
h=R(4)
k=tau**2/(6*(tau-M))
assert M<tau<3 and k>1
def out(*v):print(*(t.str(13) if isinstance(t,R) else t for t in v))

def moment():
    a=R(3)/2
    cut=R(2)/3
    u=cut.sqrt().sqrt()
    C0=2*a**a*(-a).exp()/a.gamma()
    C1=(7*(-a).exp()-one/2)/a.gamma()
    L=C0*2*(u.atanh()+u.atan())+C1*2*sq(1-cut)*(1+(cut**(-R(5)/4)-1)/3)
    tail=z*(L/z)**24*sq(prod(range(1,48,2)))
    assert L<R("5.808")
    out("K and Y L2 tail beyond 43",L,tail)
    return tail

# Low cutoffs and lower bounds from Section 9 of the projection paper.
cuts=[1,3,5,7,11,15,23,31,47,63,95,127]
low=list(map(R,[".37776",".44923",".47587",".49065",".50732",".51686",
                 ".52786",".53428",".54176",".54616",".55133",".55439"]))
caps=[]
tails=[]
for n,b in zip(cuts,low):
    j=n//2
    caps.append(mu*(2*j+1)*comb(2*j,j)/4**j)
    tails.append(y*y-b*b)
for t in range(9,27):
    n=2**t-1
    j=n//2
    caps.append(mu*(2*j+1)/sq(pi*j))
    tails.append((dV/sq(n+2)+mu*alpha/sq(sq(pi*(j+one/2))))**2)
assert all(a>b for a,b in zip(tails,tails[1:]))
assert all(a<b for a,b in zip(caps,caps[1:]))

def intceil(x):
    return int(x.upper().ceil().unique_fmpz())

def majorant(a):
    bounds=[(c*a*(a*a/2).exp()).min(one) for c in caps]
    # Choose integer weights using a pool-adjacent-violators heuristic.
    # Neither optimality nor the accuracy of the heuristic is assumed.
    # Only the subsequent evaluation at verified positive decreasing
    # integer weights is used in the proof.
    pieces=[]
    last=y*y
    prev=R(0)
    for b,t in zip(bounds+[one],tails+[R(0)]):
        u,v,count=last-t,b-prev,1
        last,prev=t,b
        while pieces and not u*pieces[-1][1]<v*pieces[-1][0]:
            x,g,n=pieces.pop()
            u+=x; v+=g; count+=n
        pieces.append((u,v,count))
    weights=[]
    for x,g,n in pieces:
        assert x>0 and g>0
        weights.extend([intceil(sq(x/g)*1000)]*n)
    assert len(weights)==len(bounds)+1
    assert all(i>=j>0 for i,j in zip(weights,weights[1:]))
    L=y*y/weights[0]
    Rhs=R(weights[-1])
    for b,t,i,j in zip(bounds,tails,weights,weights[1:]):
        L+=t*(one/j-one/i)
        Rhs+=b*(i-j)
    return sq(L*Rhs).min(y),weights

def linear(a):
    return sq(mu*a)*(a*sq((1+v1*v1)/3)+dd*a**R("1.5")/sq(12*mu))

def bandT(a):
    upper,w=majorant(a)
    out("Band radius",a,"integer weights",*w)
    return (upper/sq(2)+(alpha*sq(mu*a)+linear(a))/2).min(q*y)

def contact_moments(r,eta,tail):
    a=m*r
    assert (1+v1*v1)*a<2*R(".83811")*mu
    total2=R(0)
    product=R(0)
    for i in range(208):
        u=R(i)/4; x=R(i+1)/4
        v=r*x
        g=sq(1+p0**2)+dP*sq(v/mu)
        rem=dd*v**R("1.5")/sq(3*mu)
        if i<8:
            f=alpha+rem
        else:
            f=(sq(err**2+2*em*v+(1+v1**2)*v*v)+rem)*u/(u-M)
        total2+=f*f/4
        product+=f*g/4
    large=tail+eta*z/(m-z)
    inner=sq(mu*r*total2)+3*eta
    pair=mu*r*product+3*eta*sq(mu*a)*g+P*large
    return inner+large,pair

def prob(r,eta):
    a=R(".12"); b=R(".1")
    L=1-a-b-r
    assert L>0
    bound=mu*r*alpha/L+(2*r*dV/a)**2+3*mu*cube(2*(r*eta/b)**2/mu)/2
    a=R(".195")
    L=1-a-b-r
    assert L*h>M
    outprob=mu*r*err**2/(4*L*(h*L-M))+(2*r*dV/a)**2+(eta/(b*h))**2
    both=3*mu*cube(2*(r*eta)**2/mu)/2
    both_out=(eta/h)**2
    return bound,outprob,both,both_out

def evaluate(n,tail):
    r=one/n
    assert 0<r<R(".00223") and q*r<1
    a=tau*r
    w=y/(1-q*r); w2=w/(1-q*r)
    eta=r*q*w
    trans=r*q*(2*w+w2)
    contact,corr=contact_moments(r,eta,tail)
    total,outer,both,both_out=prob(r,eta)
    T1=bandT(a)
    T2=bandT(h*r)
    local=linear(a)/sq(2)
    xi=local+r*(T1/sq(2)+q*(eta+2*contact))
    innerT=T2+q*(eta+2*contact)
    # Six nonnegative costs, plus a fixed analytic rounding of the slope
    # of the Lee-Cardy prediction. Terms involving powers of 1/r have a
    # cancelled positive power as explained in the note.
    E0=(k-1)*err**2+a*a*A+2*sq(mu*r*alpha/2)*local/(mu*r)
    E1=3*cube((2*xi**2/(mu*r))*alpha**3/9)
    E2=3*cube((r*innerT**2/(4*mu))**2)+eta**2/(2*h*mu*r)
    E3=(4*corr+P*trans)/mu
    E4=4*(sq((total+both)/2)*T2+sq((outer+both_out)/2)*q*y)/mu
    E5=2*q*sq(total)*(4*contact+trans)/mu
    lc=R(5)/16+R(21)/128*((1-r*r)**(-2)-1)
    E=[E0,E1,E2,E3,E4,E5]
    assert all(x>0 for x in E)
    out("n",n,"T1 T2 contact product prob",T1,T2,contact,corr,total)
    out("n",n,"costs",*E,"LC",lc)
    costs=[intceil(x*10**6) for x in E]
    upperLC=intceil(lc*10**6)
    prior=2*(242264-64016)-sum(costs)
    direct=2*(242264-66157)-sum(costs)
    assert 2*(gamma+B1)-sum(E)>R(prior)/10**6
    assert 2*(gamma+B2)-sum(E)>R(direct)/10**6
    assert lc<R(upperLC)/10**6
    print("row",n,*costs,sum(costs),upperLC,prior,direct,prior-upperLC,direct-upperLC)
    return prior,direct,prior-upperLC,direct-upperLC

if __name__=="__main__":
    print("All numerical inputs are those of the companion projection working paper.")
    tail=moment()
    out("Unpenalized slopes with and without the previous rectangle",2*(gamma+B1),2*(gamma+B2))
    for n in [10000, 5000, 4500, 4000, 2000, 1000, 500, 450]:
        prior,direct,gap,gap_direct=evaluate(n,tail)
        if n==5000:assert gap_direct>2800
        if n==4500:assert gap>3800
        if n==500:assert direct>30000
        if n==4000:assert gap<0
        if n==450:assert prior<0
    print("PASS on all slope inequalities conditioned on the stated companion bounds.")
