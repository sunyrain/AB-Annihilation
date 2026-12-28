"""Hold the final cell and the rest of its proof fixed, changing one bound.

A negative diagnostic means the modified polynomial no longer proves the
inequality at this endpoint. It does not bound the true amplitude from above.
"""
from verify import *
import csv

def compare():
    with open("cells.csv",newline="",encoding="ascii") as file:
        rows=list(csv.reader(file))
    a,b,t,*v=map(int,rows[-1])
    assert (a,b,t)==(7700,8000,52860)
    l,r=R(a)/10**5,R(b)/10**5
    w=code(r)
    A=BoundInputs()
    s=Shift(R(t)/10**6,A)
    data=comp(s,A)
    c,_,_=lower(s,data,l,r)
    assert [floor_scaled(x,10**12) for x in c]==v[:5]
    J=sum((R(x)*w**j for j,x in enumerate(v[:5])),Z)/10**12
    total=(J/MU-lc(w))/w**2
    assert total>R(".000121") and total<R(".000122")
    eta=[3*rt(x) for x in tail("1.5",s.t)]
    individual=eta[0]*(rt(tail(0,s.t)[1])+w*rt(sq(s.E[1])-sq(s.W[1])))
    combined=eta[0]*rt(square_tails(s,code(l)).max(square_tails(s,w)))
    cost1=(individual-combined)/(MU*w)
    g=[rt(summass(x,y)) for x,y in zip(s.p,A.rem[1])]
    cost2=(product(g)-s.pairs)/MU
    rough_b4=-data[2]/(1-w*Q)
    cost4=(R(v[4])/10**12-rough_b4)*w*w/MU
    show("fixed threshold, contrast",s.t,r)
    show("certified polynomial score",total)
    for label,x in (("independent scalar tails",cost1),
                    ("pooled low remainders",cost2),
                    ("Cauchy before fourth-order means",cost4)):
        show(label,"score loss",x,"remaining score",total-x)
        assert total-x<R("-.00002")
    print("PASS. Each of these three single changes breaks this fixed polynomial test.")

if __name__=="__main__":
    compare()
