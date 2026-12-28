"""Rigorous scalar-threshold test for unequal diffusivities, dimension 3.

The constants in the published theorem are verified for full real intervals,
not a finite grid of contrast values. Run build.py first, or see README.
"""
from shift_data import *
from argparse import ArgumentParser
from functools import lru_cache

BR=(0,1)

def product(u):
    return u[0]*u[1]

def normpower(n,a):
    # paired odd/even sign coefficients above an even cutoff
    return R(".511")*R(n)**(-a-ONE/2)/(2*a+1)

def tail(a,t):
    a=R(a)
    x=normpower(N,a)
    return [x,(normpower(N-2,a+1).sqrt()+t*x.sqrt())**2]

def sums(a,b):
    return [x+y for x,y in zip(a,b)]

def summass(w,z):
    return sum((x*x*y for x,y in zip(w,z)),Z)

def square_tails(shift,b):
    # The joint scalar error sees only the tail of f+b sigma V_X.
    s=shift
    z=s.p[1]
    v=s.E[1]
    return nonneg(1+2*b*v[1]+b*b*sq(v)-sq([x+b*y for x,y in zip(z,s.W[1])]))

def spherical(limits,maximum,d):
    # Candidate selection can use floats. Every positive lambda gives
    # an upper bound, evaluated afterwards with Arb.
    assert len(limits)==len(d)
    c=float(maximum)
    if maximum==0:
        return Z
    x=np.array([float(a) for a in limits])
    y=np.array([float(a) for a in d])
    lo,hi=0.,10000.
    for _ in range(40):
        md=(lo+hi)/2
        v=np.minimum(x,y/md)
        if np.dot(v,v)>c*c:
            lo=md
        else:
            hi=md
    lam=R(max(1,int(hi*10**9)))/10**9
    h=lam*maximum**2
    for e,t in zip(limits,d):
        a=R(t)-lam*e
        h+=(R(t)*t-a.max(Z)*a.max(Z))/lam
    return cap(h/2,maximum*rt(sq(d)))

def weighted(z,e,g):
    # Choose one admissible Young weight at each order.
    # alpha pays for branch 0, 1/beta for branch 1.
    z0,z1=[[float(r) for r in row] for row in z]
    e0,e1=[[float(r) for r in row] for row in e]
    F,H=np.array(z0),np.array(z1)
    D,E=np.square(e0),np.square(e1)
    proposals=[]
    for a in (.11,.14,.17,.19,.21,.23,.25,.28,.33,.4,.5):
        for b in (.015,.025,.04,.055,.08,.10,.13,.16):
            if b>a:
                continue
            w=np.sqrt((H+1e-22)/(F+1e-22))
            w=np.where(w>a,np.maximum(a,np.sqrt(H/(F+D+1e-22))),
               np.where(w<b,np.minimum(b,np.sqrt((H+E)/(F+1e-22))),w))
            x=a*float(g[0])**2+float(g[1])**2/b
            x+=np.sum(w*F+H/w+np.maximum(0,w-a)*D+np.maximum(0,1/w-1/b)*E)
            proposals.append((x,a,b,w))
    _,a,b,w=min(proposals,key=lambda t:t[0])
    alpha,beta=R(str(a)),R(str(b))
    assert alpha>0 and beta>0
    v=alpha*g[0]**2+g[1]**2/beta
    for j,x in enumerate(w):
        q=R(max(1,int(x*10**6)))/10**6
        v+=q*z[0][j]+z[1][j]/q+(q-alpha).max(Z)*e[0][j]**2+(1/q-1/beta).max(Z)*e[1][j]**2
    return upper(v/2)

@lru_cache(None)
def profiles(limit,a):
    return tuple(R(min(j+1,limit))**(-R(a)/8) for j in range(N+1))

def leakage_product(prefix,d,rest,m):
    # d_0=0. Even the term at infinity is retained.
    out=None
    for c in ([16,32,64,128] if m==M else [128,256,512,1024]):
        for a in (3,4,5,6):
            w=profiles(c,a)
            h=w[-1]+sum(((w[j]-w[j+1])*prefix[j] for j in range(1,c)),Z)
            y=rest**2/w[-1]+sum((x*x/b for b,x in zip(w,d)),Z)
            v=rt(h*y)
            out=cap(out,v) if out is not None else v
    return out

def comp(shift,A,detail=False):
    s=shift
    p,f=s.p
    da,df=s.E
    B0=f[0]
    B1=dot(da,f)
    eta=[3*rt(x) for x in tail("1.5",s.t)]
    h1,h2=tail(".75",s.t),tail(1,s.t)
    k=(R("1.51"),ONE)
    hp=[rt(3*h1[j]+k[j]*h2[j]) for j in BR]
    uv=[rt(ONE/4+summass(row,w)+k[i]*h2[i]) for i,(row,w) in enumerate(zip(s.p,A.j))]
    assert all(abs(x)<=1 for x in A.C)
    rem,T=A.rem[1],A.rem[0]
    r=[[abs(x)*rt(y) for x,y in zip(row,w)] for row,w in zip(s.p,rem)]
    g=list(map(lambda v:rt(sq(v)),r))
    mid=[rt(summass(row[M+1:],w[M+1:])) for row,w in zip(s.p,T)]
    s.projected(A)
    s.cumulative()
    s.schur(r)
    s.residual(A,r)
    # Loss from the two-stage perpendicular expansion.
    def leak(lev,index):
        b=A.diag[lev]
        z=s.blocks[lev][0]
        h=[]
        for j in BR:
            w=b[j] if lev==0 else [x-y for x,y in zip(b[j],A.diag[0][j])]
            h.append(rt(summass(s.p[j],w)-sum(z[j][:index+1],Z)))
        return h
    l0=leak(0,N)
    l1=leak(1,N)
    l2=leak(1,M)
    low=[rt(a*a+b*b) for a,b in zip(l2,s.leak[M])]
    run=[rt(a*a+(rt(b*b+c*c)+d)**2) for a,b,c,d in zip(l0,l1,s.leak[N],mid)]
    rloss=s.pairs+dot(mid,low[::-1])+product(mid)
    hloss=dot(hp,run[::-1])+product(hp)
    B2=dot(s.W[0],df)-3*B0/8+dot(f,s.yy[0])
    ls=[rt(sq(a)-sq(b)) for a,b in zip(s.E,s.W)]
    esc=eta[1]*(ls[0]+eta[0])
    upperB2=upper(B2+esc+rloss+hloss+eta[0]*ls[1])
    # Cubic coefficient: projected terms are known, including both
    # scalar/perpendicular cross terms.
    u,v=s.s
    B3=sum(((ONE/2-x)*a*b for x,a,b in zip(A.I,u,v)),Z)
    B3+=dot(u,s.yy[1])+dot(v,s.yy[0])
    merrors=[]
    for i in BR:
        j=1-i
        tau=rem[j]+T[j][M+1:]
        d=[upper(abs(x)*rt(y)) for x,y in zip(s.s[j],tau)]
        # Above M the extra retained vector is orthogonal to the base,
        # but its pairing with the other branch's unseen vector is unknown.
        extra=sum((x*rt(y) for x,y in zip(d[M+1:],s.blocks[1][0][i][M+1:])),Z)
        merrors.append(spherical(s.caps[i],g[i],d)+extra)
    zerr=weighted(s.zz,s.caps,g)
    # Above N the purely scalar -I/2 term is recovered by involutivity.
    tail_sgn=abs(dot(da,df)-dot(*s.W))/2
    rtperp=[rt(a*a+b*b+c*c) for a,b,c in zip(l0,l1,s.leak[N])]
    hc=3/R(N+1)**R(".75")
    tail3=tail_sgn+hc*product(ls)+rt(hc+R("1.51")/(N+1))*dot(ls,rtperp[::-1])+Q*product(rtperp)
    # The high inputs may overlap the known projected vectors after
    # multiplication. Their cumulative low-order mass has a trace cap.
    ex=Q*(product(sums(mid,hp))+dot(eta,uv[::-1])+product(eta))
    for m,h,tau in ((M,mid,T),(N,hp,A.v)):
        for i in BR:
            j=1-i
            d=[upper(abs(a)*rt(b)+Q*rt(z)) for a,b,z in zip(s.s[j],tau[j],s.zz[j])]
            d[0]=Z
            rest=Q*rt(ls[j]**2+rtperp[j]**2)
            ex+=h[i]*(Q*g[j]+leakage_product(s.prefix[m],d,rest,m))
    loss3=Q*zerr+sum(merrors,Z)+tail3+ex
    # Fourth coefficient: projection of each factor onto constants,
    # followed by the norm bound on the remaining geometric series.
    U0=upper((u[0]+eta[0])/2)
    V0=upperB2
    assert U0<0 and V0<0
    uvnext=[rt(a*a/2-(abs(t).lower()-e).max(Z).lower()**2/4)
             for a,t,e in zip(uv,(u[0],v[0]),eta)]
    B4=U0*V0-rt(uvnext[0]**2-U0**2)*rt(uvnext[1]**2-V0**2)
    if detail:
        show("B0..B4 finite",B0,B1,B2,B3,B4)
        show("scalar, perpendicular high",*eta,*hp)
        show("omitted low, middle",*g,*mid)
        show("mixed loss: low-sector, low-middle, outer, scalar",s.pairs,rloss,hloss,esc)
        show("cubic loss: perp, two mixed, output tail, input tails, sum",Q*zerr,*merrors,tail3,ex,loss3)
        show("fourth inputs",U0,V0,*uvnext)
    # Return rigorous univariate lower coefficients, except that the
    # first-order leakage and geometric tail still depend on the cell.
    return [x.lower() for x in (B0,B1,B2-esc-hloss-rloss,B3-loss3,B4)],eta[0],upper(product(uvnext))

def code(r):
    return 2*r/(1+(ONE-r*r).sqrt())

def lower(s,data,left,right):
    b0,b1=code(left),code(right)
    C,eta,e4=data
    F=C.copy()
    F[1]-=eta*rt(square_tails(s,b0).max(square_tails(s,b1)))
    F[4]-=Q*b1*e4/(1-Q*b1)
    assert all(x<0 for x in F[2:])
    def test(b):
        z=b*b/4
        lc=(2/((1+(ONE+z).sqrt())*(1-z).sqrt())).sqrt()
        y=sum((a*b**i for i,a in enumerate(F)),Z)
        return ((y/MU-lc)/b**2).lower()
    return F,test(b0),test(b1)

def probe(A,t,r):
    start=monotonic()
    s=Shift(R(t),A)
    data=comp(s,A,True)
    a=R(r)
    _,left,right=lower(s,data,a,a)
    show("point",t,r,"gap",left,right,"seconds",round(monotonic()-start,2))

def lc(b):
    z=b*b/4
    return (2/((1+(ONE+z).sqrt())*(1-z).sqrt())).sqrt()

def small(A):
    s=Shift(Z,A)
    F,eta,_=comp(s,A)
    b20=(F[2]-eta*rt(sq(s.E[1])-sq(s.W[1])))/MU
    assert b20>R("-.18879")
    # Paired Hermite bounds in the small-contrast proof.
    w=ONE
    h=hi=Z
    m=MU
    u=sums(A.C,A.j[0])
    v=sums(A.C,A.j[1])
    for i in range(0,N,2):
        h+=w*u[i].max(u[i+1])
        hi+=w*abs(A.C[i+1])
        m-=MU*w*abs(A.C[i+2])/(i+2)
        w*=R(i+1)/(i+2)
    tail0=R(".8")*6/R(N-1)**R(".25")
    h+=tail0+R(".8")*R("1.51")/R(N-1).sqrt()
    hi+=tail0
    m-=MU*w*3/R(N)**R(".75")
    ap=rt(summass(s.p[0],u)+3*normpower(N,R(".75"))+R("1.51")*normpower(N,ONE))
    vf=rt(summass(s.p[1],v)+R("1.125")*normpower(N,Z)/N)
    dp=rt(MU*MU*h)
    dv=rt(summass(s.p[1],[i*x for i,x in enumerate(v)])+R("1.125")*normpower(N,Z))
    assert h<R("3.25") and hi<R("2.2") and m>R(".6684")
    assert ap<R(".425") and vf<R(".9") and dp<R("1.45") and dv<R(".55")
    show("small B2(0)/mu lower, m lower, hA and hI upper",b20,m,h,hi)
    show("norm bounds P,V, D P,D V",ap,vf,dp,dv)
    aa=R(".668")
    b=R(".00171")
    assert code(R(".0017"))<b and (lc(b)-1)/b**2<R(".03126")
    t=b*aa
    H=R("3.25").sqrt()
    C=(ONE/4).exp()/MU.sqrt()
    q0=3/R(8).sqrt()
    a0,v0,d,e=map(R,(".425",".9","1.45",".55"))
    w=rt(2*MU*t**3/3)
    e1=MU*aa*t*t*(ONE/6+R("2.2")/3)+aa*H*w
    e2=t*H*(v0+q0*w)+t*C*C*((a0+d)*e+(v0+e)*d+d*e*t.sqrt())*t.sqrt()+a0*q0*w/MU
    e3=b*Q**3/(MU*(1-b*Q))
    gap=aa*R(".6684")-aa**2/2-R(".18879")-R(".03126")-e1-e2-e3
    show("small losses and normalized gap",e1,e2,e3,gap)
    assert gap>R(".0004")

def cells():
    pts=[170,193,219,249,284,326,376,435,505,590,690,807,943,1100,1280,
         1490,1730,2010,2330,2700,3120,3600,4140,4740,5370,6030,6660,7240,7700,8000]
    for a,b in zip(pts,pts[1:]):
        u=13350 if b<7200 else 13360
        v=1000*(a+b)
        t=(a*b*u+v//2)//v
        if b==8000:
            t=52860
        yield a,b,t

def floor_scaled(x,scale):
    return int((x*scale).lower().floor().unique_fmpz())

def proof(filename):
    import csv
    start=monotonic()
    A=BoundInputs()
    assert R(".75")*R(".25").gamma()/(R(".75")-ONE/N)**R(".25")<3
    assert MU**3*(R(N-1)/(N-2)).sqrt()<R(".511")
    assert R("1.5")*(ONE/(12*(N-1))).exp()<R("1.51")
    assert (2/PI).sqrt()<R(".8")
    small(A)
    minimum=10**6
    rows=[]
    for i,(x,y,t) in enumerate(cells(),1):
        s=Shift(R(t)/10**6,A)
        a,b=R(x)/10**5,R(y)/10**5
        data=comp(s,A,detail=(y==8000))
        coefficients,_,_=lower(s,data,a,b)
        packed=[floor_scaled(v,10**12) for v in coefficients]
        assert packed[1]>0 and all(v<0 for v in packed[2:])
        def evaluate(r):
            z=code(r)
            J=sum((R(v)*z**i for i,v in enumerate(packed)),Z)/10**12
            return floor_scaled((J/MU-lc(z))/z**2,10**6)
        l,h=evaluate(a),evaluate(b)
        minimum=min(minimum,l,h)
        show("cell",i,x,y,t,l,h)
        rows.append([x,y,t,*packed,l,h])
    assert minimum>=100
    with open(filename,"w",encoding="ascii",newline="") as f:
        c=csv.writer(f,lineterminator="\n")
        c.writerow(["rl_1e5","ru_1e5","t_1e6"]+[f"F{i}_1e12" for i in range(5)]+["lower_l_1e6","lower_u_1e6"])
        c.writerows(rows)
    show("PASS",len(rows),"cells, minimum millionths",minimum,"elapsed seconds",round(monotonic()-start,2))

if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--probe",nargs=2,metavar=("T","R"))
    parser.add_argument("--small-only",action="store_true")
    parser.add_argument("--out",default="cells.csv")
    args=parser.parse_args()
    if args.probe:
        probe(BoundInputs(),*args.probe)
    elif args.small_only:
        small(BoundInputs())
    else:
        proof(args.out)
