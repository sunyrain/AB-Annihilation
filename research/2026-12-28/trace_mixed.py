"""Use the active-coordinate Gram matrices to bound traces and mixed pairings.

The small retained rectangle in B is a named analytic and numerical input
from J. Qiu, v2, Appendix C (DOI 10.5281/zenodo.25314881). The sign matrix
and residual Schur bound follow that source and the 27 December supplement.
"""
from rank_projection import *

EVEN=range(2,33,2)
ODD=range(1,128,2)

def residual_loss(v,orders,target):
    # Weighted absolute row sums on a fixed active-count subspace.
    weights={i:v[i].sqrt() for i in orders}
    best={i:ZERO for i in orders}
    for k in range(1,max(orders)+1):
        low=[i for i in orders if i>=k]
        if k>target:
            for i in low:
                best[i]=best[i].max(weights[i])
            break
        rows={i:[sign_matrix(i-k,j-k) for j in range(k+(1-(i-k)%2),target+1,2)]
              for i in low}
        for i in low:
            row=ZERO
            for j in low:
                a=int(i==j)-sum((x*y for x,y in zip(rows[i],rows[j])),ZERO)
                row+=abs(a)*weights[j]
            best[i]=best[i].max(row)
    return sum(weights[i]*best[i] for i in orders).sqrt()

def residual_trace(v,N,z):
    odd=int(z==1)
    der=int(z==2)
    k0=1 if z else 2
    previous=ZERO
    s=m=ZERO
    for i in range(2-odd,N+1,2):
        r=v[i]*(i-1 if der else 1)
        h=abs(hz(i-k0-der))
        weight=(h/r.sqrt()).max(previous)
        previous=weight
        s+=weight*r
        m+=h*h/weight
    return m*s

def next_cap(N,K,z):
    i0=N+(1 if z==1 else 2)
    a=R(i0)/2
    c2=PI.sqrt()*a.gamma()/((a+R(1)/2).gamma()*2)
    # Bigger K is harmless. This lower bound for h uses the derivative offset.
    j0=R(i0-K-int(z==2))/2
    assert j0>1
    c1=(PI*(j0-R(1)/2))**(-R(1)/2)
    assert c1<c2
    return c1,c2

def tail_estimates(data,N,table):
    # Complete all omitted rows through 1024. Beyond that use Appendix B.3.
    # The upper bound on J-I^2 in the trace tails is from the stronger
    # 1-I <= 3 n^{-3/4} of the 25 December addendum.
    K=1024
    assert N%2==0 and 128<=N<=K
    beta=R(".596")
    co=MU**3*(R(K+1)/K).sqrt()
    ce=MU**3*(R(K+2)/K).sqrt()*(K+2)/(K+1)
    assert co<R(".511") and ce<R(".520")
    assert R(".75")*R(".25").gamma()/(R(".75")-ONE/K)**R(".25")<3
    def U(j,a):
        return ONE/((j-2)*R(a).sqrt()**(j-2))
    # Scalar and orthogonal tail squares for P, Y.
    bp=co*beta**2*U(5,K)
    br=co*(beta*U(4,K)+(R("1.51")-beta**2)*U(5,K))
    yp=ce*(U(5,K+1)+2*U(7,K+1))
    yr=ce*(beta*U(6,K+1)+(1-beta**2)*U(7,K+1))
    # n*v_n, v_n<=c_e*n^(-5/2)*(3*n^(-3/4)+1/n)
    tY=ce*(3*R(K+1)**(-R("1.25"))/R("2.5")+U(5,K+1))
    tP=co*(6/R(K)**R(".25")+R("1.51")/R(K).sqrt())
    tV=ce*(6/R(K+1)**R(".25")+1/R(K+1).sqrt())
    # The sum of b_{(i-1)/2}*(1-2I_i+J_i) for odd i controls the sliced step.
    tailJ=R(".511")/MU**2*(6/R(K)**R(".25")+R("1.51")/R(K).sqrt())
    tailI=R(".511")/MU**2*(6/R(K)**R(".25"))
    hJ=tailJ
    hI=tailI
    dPX=tP
    dXX=tV
    dV=ce*(3*R(K+1)**(-R("1.25"))/R("2.5")+U(5,K+1))
    hCS=co*(6/R(K)**R(".25")+1/R(K).sqrt())
    # For J*=I+2T*, use the positive part of JJ*-I. The omitted tail
    # is bounded in adjacent even/odd pairs starting with even i=K.
    defect=ZERO
    prev=ZERO
    mean=ONE
    for i in range(1,K+1):
        if i<=N:
            a,v,I,C=data[i]
            Iv=[I]+[table[i][2][d-1][0]/((-1)**(i*d)) for d in range(1,4)]
        else:
            I,C,E=integrate(i,3)
            Iv=E[0][:4]
            a=coeff(i)*(i%2-I)
            v=coeff(i)**2*(I+C-I**2)
            if i%2:
                bp+=a*a
                br+=v
                tP+=i*v
            else:
                yp+=a*a
                yr+=v
                tY+=i*v
                tV+=i*(i-1)*v
        if not i%2:
            mean-=central(i//2-1)*(1-I)/i
        def apow(d):
            return sum(Iv[j]*comb(d,j)*i**j for j in range(d+1))/(1+i)**d
        adj=(apow(1)+4*apow(2)-8*apow(3))/3
        a0=R(3)*(i-1)/4
        p0=4/PI.sqrt()*(a0+1).gamma()/(a0+R("1.5")).gamma()*R(i).sqrt()/(i+1)**2
        z=4*adj+p0
        assert z>0 and z<1
        if i%2:
            assert adj.overlaps(C)
            # For i=1 use |g_1(x)| <= M r <= 1/10 separately.
            defect+=central((i-1)//2)*(prev.max(z) if i>1 else z/100)
        else:
            prev=z
        if i%2:
            hJ+=central((i-1)//2)*(1-I+C)
            dPX+=i*a*a+(i-1)*v
            if i>1:
                hI+=central((i-1)//2)*abs(1-I)
                hCS+=i*coeff(i)**2*(1-I+(1-1/R(i+1).sqrt())/i)
        else:
            dXX+=(i-1)*(i*coeff(i)**2*(1-I)**2+(i-2)*v)
            dV+=i*coeff(i)**2*(1-I+C)
    defect+=R(".8")*(R("6.04")/R(K-1).sqrt()+1/R(K-1)**R("1.5"))
    out("Hdefect hJ hI",defect,hJ,hI)
    out("dPX dXX dV dCS",dPX.sqrt(),dXX.sqrt(),dV.sqrt(),hCS.sqrt())
    out("Tails of P,Y norms",bp.sqrt(),br.sqrt(),yp.sqrt(),yr.sqrt())
    out("Tail weighted for traces",tY,tP,tV)
    p2=bp+br+sum(a*a+v for n,(a,v,_,_) in data.items() if n%2)
    y2=yp+yr+sum(a*a+v for n,(a,v,_,_) in data.items() if not n%2)
    spmean=sum(coeff(n)*a for n,(a,v,_,_) in data.items() if n%2)
    spmean-=(bp*co*U(3,K)).sqrt() if N==K else bp.sqrt()
    out("Norm P,Y, lower mean SP",p2.sqrt(),y2.sqrt(),spmean)
    cm=MU*(R(K+2)/K).sqrt()
    mlo=mean-3*cm/R(K+1)**R("1.25")/R("2.5")
    mhi=mean+cm*U(5,K+1)
    out("mean of zero slice over mu",mlo,mhi)
    assert mlo>R(".83811") and mhi<R(".83829")
    return (bp,br,yp,yr),(tY,tP,tV),(dPX.sqrt(),dXX.sqrt(),dV.sqrt(),
        hCS.sqrt(),defect,hJ,hI,p2.sqrt(),y2.sqrt(),spmean)

def fits(g,k,N,projection):
    # g uses n-1 as row index. k=0 is handled by one explicit vector.
    odd=list(range(1,N+1,2))
    even=list(range(2,N+1,2))
    pref=lambda i,j: sign_matrix(i-k,j-k) if min(i,j)>=k else ZERO
    M=arb_mat([[pref(i,j) for j in even] for i in odd])
    Go=arb_mat([[g[i-1,j-1] for j in odd] for i in odd])
    Ge=arb_mat([[g[i-1,j-1] for j in even] for i in even])
    X=M.transpose()
    # For odd i calculate the projected energy of SY. On the even side
    # retain SP (including its scalar mean). Both are lower bounds up
    # to the triangle correction from omitted input orders >N.
    Os=Ge*X
    Es=Go*M
    for r,i in enumerate(odd[:128]):
        projection[i]+=sum(M[r,c]*Os[c,r] for c in range(len(even)))
    for c,j in enumerate(even[:128]):
        projection[j]+=sum(M[r,c]*Es[r,c] for r in range(len(odd)))
    d=sum(Go[i,i] for i in range(len(odd)))-sum((x*y for x,y in zip(M.entries(),Es.entries())),ZERO)
    e=sum(Ge[i,i] for i in range(len(even)))-sum((x*y for x,y in zip(X.entries(),Os.entries())),ZERO)
    if k==0:
        q=arb_mat([[sign_matrix(i,0)] for i in odd])
        delta=(q.transpose()*Go*q)[0,0]
        projection[0]+=delta
        d-=delta
    val=sum(g[i-1,j-1]*M[ii,jj] for ii,i in enumerate(odd) for jj,j in enumerate(even)
            if i>127 or j>32)
    assert d>=0 and e>=0,(k,d,e)
    return val,d,e

def measure(N=192,D=14,K=10):
    start=monotonic()
    ellipse()
    data,table=project(N,D,K)
    tail,tt,norms=tail_estimates(data,N,table)
    projection=[ZERO]*257
    rem={n:u[1] for n,u in data.items()}
    total=[ZERO,ZERO,ZERO]
    mixed_trace=ZERO
    joint=ZERO
    q2=ZERO
    C,Dp,Dy=ZERO,ZERO,ZERO
    direct=ZERO
    vec0=arb_mat([[data[i][0] for i in range(1,N+1)]])
    a0,d0,e0=fits(vec0.transpose()*vec0,0,N,projection)
    direct=sum(data[i][0]*data[j][0]*sign_matrix(i,j) for i in ODD for j in EVEN)
    for k,G in gram(table,K):
        for n in range(1,N,2):
            if n>k:
                joint+=(n-k)*((n+1-k)*G[n,n]+G[n-1,n-1]-2*R(n+1-k).sqrt()*G[n,n-1])
        for n in range(1,N+1):
            rem[n]-=G[n-1,n-1]
            assert rem[n]>0,(n,k,rem[n])
        pv={}
        for z in range(3):
            der=int(z==2)
            odd=int(z==1)
            if k%2!=(odd+der)%2:
                continue
            vec=arb_mat([[hz(n-k-der)*(R(n-k).sqrt() if der else 1)
                 if n>=k+der and n%2==odd else ZERO for n in range(1,N+1)]])
            total[z]+=(vec*G*vec.transpose())[0,0]
            pv[z]=vec
        if k==2:
            q2=total[0]
        if k%2:
            mixed_trace+=(pv[1]*G*pv[2].transpose())[0,0]
        a,d,e=fits(G,k,N,projection)
        direct+=sum(G[i-1,j-1]*sign_matrix(i-k,j-k) for i in ODD for j in EVEN if min(i,j)>=k)
        C+=a
        Dp+=d
        Dy+=e
        out("active",k,"trace squares",*total,"new B block",a/MU)
    intervals=[]
    params=[]
    for z in range(3):
        q=total[z]
        s=residual_trace(rem,N,z)
        c1,c2=next_cap(N,K,z)
        t=tt[z]
        lo=(q.sqrt()-(c1*t).sqrt()).max(ZERO)**2
        hi=q+s+c2*t+2*(t*(c1*q+c2*s)).sqrt()
        out("trace",z,"low known, resid, caps, high",q,s,c1,c2,t)
        out("trace norm",z,lo.sqrt(),hi.sqrt())
        params.append((q,s,c1,c2,t,hi.sqrt()))
        if z==0:
            lo=R(".83811")**2/PI+lo/2
            hi=R(".83829")**2/PI+hi/2
            out("A interval",lo,hi)
            intervals.append((lo,hi))
    q=total[1]+total[2]+2*mixed_trace
    s=(params[1][1].sqrt()+params[2][1].sqrt())**2
    c1=params[1][2].max(params[2][2])
    c2=params[1][3].max(params[2][3])
    t=(tt[1].sqrt()+tt[2].sqrt())**2
    sum_pv=q+s+c2*t+2*(t*(c1*q+c2*s)).sqrt()
    out("mixed P(0),V'(0) low inner and total sum norm",mixed_trace,sum_pv.sqrt())
    b0,b1,y0,y1=tail
    dr=residual_loss(rem,ODD,32)
    er=residual_loss(rem,EVEN,127)
    br=(sum(rem[i] for i in range(129,N+1,2))+b1).sqrt()
    yr=(sum(rem[i] for i in range(34,N+1,2))+y1).sqrt()
    err_res=(dr*yr+er*br+br*yr)/MU
    err0=((d0*y0).sqrt()+(e0*b0).sqrt()+(b0*y0).sqrt())/MU
    err1=((Dp*y1).sqrt()+(Dy*b1).sqrt()+(b1*y1).sqrt())/MU
    out("res dr er br yr",dr,er,br,yr)
    out("represented d e",Dp.sqrt(),Dy.sqrt())
    out("B additions scalar, known",a0/MU,C/MU)
    out("B errors scalar, known, residual",err0,err1,err_res)
    err=err_res+err0+err1
    rectangle_error=(sum(rem[i] for i in ODD)*sum(rem[j] for j in EVEN)).sqrt()/MU
    out("Direct retained rectangle and error",direct/MU,rectangle_error)
    assert direct/MU-rectangle_error<R("-.062300") and direct/MU+rectangle_error>R("-.062301")
    out("B interval without prior mixed sum",(direct+a0+C)/MU-rectangle_error-err,
        (direct+a0+C)/MU+rectangle_error+err)
    B=(R("-.062301")+(a0+C)/MU-err,R("-.062300")+(a0+C)/MU+err)
    out("B interval",*B)
    out("kappa interval",intervals[0][0]+B[0],intervals[0][1]+B[1])
    assert N>=128
    a0s=sum(central((i-1)//2)*(data[i][2]-data[i+1][2])**2 for i in range(1,N,2))*MU**2
    # |1-I_i| <= 3 i^(-3/4). Both lie in [1-3 i^(-3/4),1+1/i].
    a0s+=R(".511")*(3+R(N)**R("-.25"))**2/(2*N)
    rnorm=sum((i-1)*((i*rem[i+1]).sqrt()+rem[i].sqrt())**2 for i in range(1,N,2))
    dperp=(joint+rnorm+(tt[1].sqrt()+tt[2].sqrt())**2).sqrt()
    out("Crossing derivative scalar, joint, residual, orthogonal",a0s.sqrt(),joint.sqrt(),rnorm.sqrt(),dperp)
    sy={}
    sp={}
    for i in (1,3,5,7,11,15,23,31,47,63,95,127,191,255):
        if i>=N:continue
        sy[i]=(sum(projection[1:i+1:2]).sqrt()-(y0+y1).sqrt()).max(ZERO)
        sp[i+1]=(sum(projection[:i+2:2]).sqrt()-(b0+b1).sqrt()).max(ZERO)
        out("Projected SY, SP through",i,i+1,sy[i],sp[i+1])
    out("seconds",round(monotonic()-start,1))
    bdir=(direct+a0+C)/MU-rectangle_error-err
    return intervals[0],B,table,params,q2,sum_pv.sqrt(),norms,sy,sp,bdir,a0s.sqrt(),dperp

if __name__=="__main__":
    parser=ArgumentParser()
    for name,value in (("N",192),("D",14),("K",10)):
        parser.add_argument("--"+name,type=int,default=value)
    args=parser.parse_args()
    measure(args.N,args.D,args.K)
