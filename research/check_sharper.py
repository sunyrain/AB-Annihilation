"""Rounded inequalities in Sharper-Contrast.tex, Sections 2 through 14.

Use Python-FLINT with assertions enabled.  All decisions are made by interval
comparisons.  No finite test is used to infer a PDE or a stochastic estimate.
"""
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O")

ctx.prec = 160
R = arb
PI = R.pi()
ONE = R(1)
K = R(7)/4
D = R(11)/8
D_MIN = R(5)/4
RMAX = R(3)/11
DELTA = R("1e-10")
TAU = ONE/65536
EPS = ONE/100000
P = 1+EPS


def passed(name, value=None):
    print("PASS", name, *(() if value is None else (value,)))


def slope():
    # Section 2. The tangent for the first branch is a positive quadratic.
    assert R(".35")**2 < 4*R(".3")*R(".12")

    def g(x):
        t = R(x)
        return R("9.8")*(t/4).exp()-R(".7")*t*t-R("2.8")*t-R("1.43")

    def gp(x):
        t = R(x)
        return R("2.45")*(t/4).exp()-R("1.4")*t-R("2.8")

    assert g("-4.5") > 0 and g(0) > 0 and R("9.8")/16 < R("1.4")
    assert gp(0) < 0 and R("-.23") < gp(6) < 0 and g(6) > R(".45")
    assert R("9.8")/16*R("1.5").exp()-R("1.4") > 1
    assert R(".45")-R(".23")**2/2 > 0
    m = R(".7")*R("5.25")+R("1.4")+R("9.68")
    m -= R("9.8")*R("-1.125").exp()*(R(4)/3)**5
    assert m > R("1.3")
    assert RMAX*R("10.9") < 3 and D*(3+7*RMAX) < 8
    passed("heat slope and lower bound on the truncated square", m)


def cells():
    d, a = R("1e-6"), ONE/4
    root = (4*PI*(4+a))**(-2)*(-1/(4*(4+a))-4*K/a).exp()
    child = ONE/64*(-R(5).sqrt()-32*(TAU+DELTA)).exp()
    assert root > R("1e-20") and child > ONE/1000
    assert ONE/8 + K*(TAU+DELTA) < a
    assert R(2).exp()*(4*PI*a)**2 < 80
    h = d*d/160
    mass = (4*PI*h)**2*(h/a)**3*(-R(20).sqrt()).exp()/(2*d**4)
    assert mass > R("1e-46")
    assert 4*(2*d*d/DELTA).exp() < 5
    assert 5*(1+K)**2 < 40 and 2*K*40 <= 140
    assert 160**2 >= 140*160
    assert 320+3*40 == 440
    low = 2*d*R(5).sqrt()/DELTA.sqrt()+(K*R(40).sqrt()+D)/2
    assert low < 7 and 2*(440+4)+49 < 1000
    assert 80*10000 == 8*10**5  # .0008 after dividing by the retained mass
    bad = 16*(D*(TAU+DELTA)/PI).sqrt()+RMAX**2
    bad += 1000*DELTA/(D_MIN*TAU)+R(".0016")
    assert bad < R(".13") < R(10)**(-R(54)/62)
    assert 10**(R(125)/62) < 200 and R(".98")/62 > ONE/64
    passed("root, child, cell mass and smoothing delay", mass)
    passed("upper bound on the stopped fraction", bad)

def adjoint():
    # Section 6. Complete the square in the exterior radius.
    aa = ONE/14-ONE/16-ONE/256
    assert aa > 0 and (ONE/7)**2/(4*aa)-ONE/14 < 1
    assert 64/(4*PI**2) < 2
    assert 4*R(1).exp()*(PI*256)**2 < 10**8
    assert 2*2*10**4 < 10**5
    assert R(9)/512-ONE/60 > ONE/3840
    assert 10**5+404 < 10**6
    # Sections 7 and 7.1. Both signs and the tilt.
    assert (K*K+1).sqrt() < R("2.02") and 320-K > 318
    assert R(3)/7+R(3)/8 < R(".81")
    assert R(".81")+R(2).sqrt()+R("2.02")/318 < R("2.24")
    a = ONE/14-R("2.02")**2/159-R("4.04")/318
    assert a > R(".033") and a*80**2 > R("2.24")*80+ONE/4
    assert 2*(2*80+1) == 322
    assert (ONE/640)**2/(4*(ONE/2560-ONE/3000)) < R(2).log()
    assert 2*R(2).sqrt()*32*(322+80*2) < 10**5
    passed("tilted backward estimate, absorption margin", a)


def integrability():
    assert 20/R("1.5").sqrt()+8 < 25
    assert 2*(1+R(400).log()) < 14 and 25+2*14 < 54
    assert 96+128+4*54 < 512
    assert (6*512+12)**2 < 213**3
    assert R(213)**(R(3)/14) < R("3.2")
    assert 1/(1-R("3.2")*RMAX) < 8
    # Interpolate heat and gradient kernel bounds before integrating in time.
    a = R(28)/27
    for k, c in [(ONE/14, 1), (R(4)/7, 2)]:
        assert k*a < 1 and c*(2**(1-k*a)/(1-k*a))**(1/a) < 100
    assert 8*10**8*2*10**12 < 10**24
    assert R(512)**(EPS/2) < 2
    # Six dyadic boxes, both data and source.
    assert 4*4*sum(R(2)**(P*k) for k in range(6)).sqrt() < 400
    assert 8*R(32)**(P/2) < 50
    assert (1+(6000*PI).sqrt())**4 < 4*10**8
    assert 10**5*4*10**8*(2*10**27+400+50) < 10**44
    assert 10**44*R(-300).exp() < ONE/2
    assert 3840*28 == 107520 > 96000
    passed("space-time exponent 28/13 and resampling recursion")

def spectral():
    # a >= 4.  J_0 = 10^5 a,  10^35 a^6 <= M < 2*10^35 a^6.
    assert 28 <= 7*4 and 10**10 >= 10**5*3840*7
    assert 2*10**5+2*81*4*1000 < 10**11
    assert 0 < 6*EPS < 1
    cost = R(2*10**35)**EPS
    assert 10**11*cost*10**20/10**35 < R(".001")
    assert 2*10**11*cost*(4*10**70+10**20) < 10**83
    assert 2*10**11*cost*4*10**70*10**45 < 10**130
    assert 130*R(10).log()+13+20*R(2).log() < 10**5
    assert 2*10**83*4**13 < 10**92 and 45*7+92 < 59*7
    assert 4300**2 > 100*107520
    assert 59*R(10).log() < 4300**2*(ONE/107520-ONE/645120)
    c = PI**2*8600**4/2 + 2*PI**2*(4*645120)**2
    assert c < 4*10**16
    passed("scale summation and covariance integral", c)


def inverse():
    a = R(27)
    det = 1-RMAX**2*(1+3*a/8)
    assert det > 0
    c = 26*RMAX**2/4*(R("1.5")+(1+RMAX)/a)/det
    beta = R(33)/20
    assert c < R("4.4") and R("8.8")/R("5.4") < beta
    b, upper = R(".0057"), R(".0105")
    assert 2*(R("1.2701")/2)**26*(1+R("2.7")*D)**beta < b**beta
    integral = b**beta*(2**beta/R(".08")+2/(2-beta))+b/(beta-1)+b+2*b*b
    shift = R(".00001")+R(".44")*integral
    assert shift < upper
    eta, lam = R(".06"), R(".805")
    assert R("1.08")+upper/eta < R("1.27")
    assert P+2*upper < R("1.27")*lam
    assert (P+upper)**2/(4*(2*lam-1))+R("1.08")*upper+upper**2/eta < R(".44")
    q = ((3+eta)/(3-2*lam-eta)).sqrt()
    assert q < R("1.52")
    passed("matrix completion cost", c)
    passed("shift bound", shift)
    passed("quotient factor", q)


def close():
    k, h, a = R(".905"), R("1e-8"), R("1.001")
    b = 1-k+EPS
    assert (1+b*h)/a < 1-EPS/2 and k*(2-EPS)-EPS > 0
    assert 2*k-b > 0 and 1/(2*k-b) > h
    v = 2*k-b*(a+(1/h).log()-(2*k-b).log())
    assert v > R(".015")
    cost = 2**P*h**2*4*10**16/(32*PI**2*D_MIN**2)
    assert cost < R(".017")
    q2 = R("1.52")**2
    feedback = RMAX**2/(1-k**2)*(q2+R(".017")*(1+q2))
    assert feedback < R(".98")
    passed("supersolution margin", v)
    passed("low-frequency penalty", cost)
    passed("squared feedback at diffusivity ratio 7/4", feedback)


if __name__ == "__main__":
    slope()
    cells()
    adjoint()
    integrability()
    spectral()
    inverse()
    close()
    print("160-bit scalar checks only. Analytic and particle-limit inputs need review.")
