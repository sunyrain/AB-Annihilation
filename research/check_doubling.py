"""Outward-rounded checks for Doubling-Contrast.tex.

Only scalar inequalities are verified. No finite simulation substitutes
for the Gaussian, energy or equation arguments.
"""
from flint import arb as R, ctx

if not __debug__:
    raise RuntimeError("Run without -O")
ctx.prec = 160
ONE = R(1)
PI = R.pi()
EPS = R("1e-5")
P = ONE+EPS
K = R(2)
D = R("1.5")
D0 = R(11)/8
TAU = ONE/65536
DELTA = R("1e-10")
RATIO = ONE/3
NU, ETA = R("1.38"), R(".015")
Q = R(".020")
V, E = R("1.37"), R(".0175")
JOIN = R("5e-9")


def slope():
    # Check each linear function on a closed cell by its smaller endpoint.
    n = 1000
    for d in [1, 2]:
        A = R("4.05")
        eta = R("1.236")
        for i in range(18*n):
            lo = ONE*i/n
            hi = ONE*(i+1)/n
            p = A-2*d+(d-eta)*(lo if d == 2 else hi)
            q = A-d+(R(d)/2-eta)*lo/2
            if q < 0:
                bound = q*(lo/2).exp()
            else:
                bound = q*(hi/2).exp()
            assert 46*p > bound
        if d == 1:
            assert R(9).exp() > 46
            assert 18*R(".368")-R("3.05") > 18*R(".236")-R("2.05")
        else:
            assert R(".118")*18 > R("2.05")
    assert 2*R(46).log() < R("7.7")
    assert 2*(R("7.7")+2) < 20
    print("PASS two Gaussian comparisons on 36,000 cells and both tails")


def density():
    d, H = R("2e-6"), ONE/4
    R0 = (4*PI*(4+H))**(-2)*(-1/(4*(4+H))-4*K/H).exp()
    assert R0 > R("1e-20")
    child = (R(4)/46)**2*(-R("7.7").sqrt()-80*(TAU+DELTA)).exp()
    assert child > ONE/3000
    assert ONE/8+K*(TAU+DELTA) < H and R(2).exp()*(4*PI*H)**2 < 80
    h = H*R(2)**(-44)
    assert d*d/(16*h) > 16
    mass = (4*PI*h)**2*(R(4)/46)**44*(-2*R("7.7").sqrt()).exp()/(2*d**4)
    assert mass > R("1e-53")
    assert 4*(2*d*d/DELTA).exp() < 5
    assert 5*(1+K)**2 <= 45 and 2*K*45 == 180
    assert 360+3*45 == 495
    low = 2*d*R(5).sqrt()/DELTA.sqrt()+(K*R(45).sqrt()+D)/2
    assert low < 9 and 2*(495+4)+9**2 < 1100
    bad = 16*(D*(TAU+DELTA)/PI).sqrt()+RATIO**2
    bad += 1100*DELTA/(D0*TAU)+R(".0016")
    assert bad < R(".162") < R(".165") < R(10)**(-ONE*62/80)
    assert 10**(ONE*140/80) < 100
    print("PASS equal-mass construction", mass)
    print("PASS low-density stopped fraction", bad)


def spectral_inputs():
    a = ONE/16-ONE/18-ONE/512
    assert a > 0 and (ONE/8)**2/(4*a)-ONE/16 < 1
    assert 64/(4*PI**2) < 2
    assert 4*R(1).exp()*(PI*512)**2 < 10**8
    assert ONE*25/1296-ONE/55 > ONE/4600 and 55*81 <= 4600
    assert 4*10**4+204 < 10**6
    x = (1+1/R(2).sqrt())/2
    assert R(".5")*(1-x*x) > R(".13") and 7*x > 4
    assert (K*K+1).sqrt() < R("2.24") and 192-K >= 190
    assert R(".75")*190 >= 142
    coef = R(".13")-R("2.24")**2/142-R("4.48")/190
    assert coef > R(".071")
    assert 1+R(2).sqrt()+R("2.24")/190 < R("2.45")
    assert coef*40**2 > R("2.45")*40+ONE/4 and 2*(2*40+1)==162
    assert (ONE/384)**2/(4*(ONE/1536-ONE/1700)) < R(2).log()
    assert 2*R(2).sqrt()*32*(162+40*2) < 10**5
    assert R(213)**(R(6)/32) < R("2.75")
    assert 12*(12-11) == 12
    assert 12*10**8*2*10**12 < 10**24
    for k, c in [(ONE/16, 1), (R(9)/16, 2)]:
        q = R(32)/31
        assert k*q < 1 and c*(2**(1-k*q)/(1-k*q))**(1/q) < 100
    assert R(512)**(EPS/2) < 2 and 8*R(32)**(P/2) < 50
    assert 16*sum(R(2)**(P*k) for k in range(6)).sqrt() < 400
    assert (1+(3400*PI).sqrt())**4 < 2*10**8
    assert 10**5*2*10**8*(2*10**27+400+50) < 10**44
    assert 10**44*R(-300).exp() < ONE/2
    assert 4600*32 == 147200 > 3400*36
    print("PASS absorption margin for the tilted equations", coef)


def spectral_sum():
    assert 32 == 8*4 and 10**10 >= 10**5*4600*8
    assert 2*10**5+2*81*4*1000 < 10**11
    assert 0 < 6*EPS < 1
    cost = R(2*10**35)**EPS
    assert 10**11*cost*10**20/10**35 < R(".001")
    assert 2*10**11*cost*(4*10**70+10**20) < 10**83
    assert 2*10**11*cost*4*10**70*10**45 < 10**130
    assert 130*R(10).log()+13+20*R(2).log() < 10**5
    assert 2*10**83*4**13 < 10**92 and 45*8+92 < 57*8
    assert 5200**2 > 100*147200
    assert 57*R(10).log() < 5200**2*(ONE/147200-ONE/600000)
    assert 4*R(-5200**2*ONE/600000).exp() < R("1e-15")
    assert PI**2*5201**4/2*(1+R("1e-12"))**2 < 4*10**15
    print("PASS multiscale moment and chaos support costs")


def profile_grid():
    # x=a/H, y=b/H, y+gamma*x >= R on the profile superlevel set.
    grid = []
    for i in range(-40, 41):
        alpha = R(i)/40
        w = R(2).sqrt()*(R(2).sqrt()*alpha).atan()
        j = (1+2*alpha*alpha).sqrt()
        x = (1+alpha)*w.exp()/(2*j)
        y = (1-alpha)*(-w).exp()/(2*j)
        gam = (-2*w).exp()
        intercept = (-w).exp()/j
        assert (y+gam*x-intercept).contains(0)
        if grid:
            assert x > grid[-1][0]
        grid.append((x, gam, intercept))
    return grid


def source_envelope():
    # Upper bound on the maximum of a quadratic on each interval.
    # The relevant negative part is zero beyond z=1.60.
    grid = profile_grid()
    lam = 2-NU
    M = 15
    den = 1-RATIO**2*(1+R(3)*(M+1)/8)
    assert den > 0
    c = M*RATIO**2/4*(R("1.5")+(1+RATIO)/(M+1))/den
    assert c < 3 and (1+c)*R(11)/28 < R(11)/7
    n = 320
    vals = []
    # Keep an extra zero-height point at the end for the final cutoff.
    for i in range(n+1):
        z = R(i)/200
        upper = R("-100")
        for f in [R(0), Q]:
            for j, (x, gamma, intercept) in enumerate(grid):
                lo = x*z
                if j+1 == len(grid):
                    gamma, intercept = R(0), R(0)
                    hi = None
                else:
                    hi = z*grid[j+1][0]
                a = gamma-lam
                b = P+2*f*(NU-1+gamma)-intercept*z
                c0 = f*(P+2-2*intercept*z)+(NU+1/ETA)*f*f

                def val(t):
                    return (a*t+b)*t+c0

                upper = upper.max(val(lo))
                if hi is not None:
                    upper = upper.max(val(hi))
                if a < 0:
                    peak = -b/(2*a)
                    if not (peak < lo or (hi is not None and peak > hi)):
                        upper = upper.max(val(peak))
                else:
                    assert a > 0 and hi is not None
        vals.append(upper.max(R(0)))
    assert vals[-1].is_zero()
    for j in range(n-1, -1, -1):
        vals[j] = vals[j].max(vals[j+1])

    # Integral upper sums. The source thresholds get a 1e-5 smoothing margin.
    step = 4096
    powers = [R(0)]
    for j in range(1, step):
        v = 1+R(11)*j/(7*(step-j))
        powers.append(v*v.sqrt())
    total = R("1e-6")
    for i in range(n):
        th = R(i+1)/200+EPS
        b = 2*(th/2)**M
        cost = 1+sum((b*x).min(ONE) for x in powers[1:])
        total += (vals[i]-vals[i+1])*cost/step
    assert vals[0] < 1 and total < R(".016662") < R(".019")
    print("PASS 52,002 quadratic bounds and 4,096 heat integration cells", total)


def time_weight():
    k = (1+(2-E)/V).sqrt()
    s = (P*(1+1/V)/k-1)/2
    z = 2*k*JOIN
    assert R(".05") < s < R(".055") and z < R("2e-8")
    L = (1+1/z).log()
    integral = L-R(".75")+z*L+R(-1).exp()+2*s/(1-s)
    assert integral+R(".18") < (1/s)-1/(1-EPS/2)
    low = k*(2-EPS)-EPS-P/V-(k*k-1)*JOIN
    assert low > 2
    penalty = V*(R(2)**P)*JOIN**2*4*10**15/(32*PI**2)
    assert penalty < R(".000868")
    assert 8*penalty < NU-V and 2*penalty < E-ETA
    print("PASS positive time profile, join margin", (1/s)-1/(1-EPS/2)-integral)
    print("PASS excess frequency cost", penalty)
    print("PASS remaining strict margins", NU-V-8*penalty, E-ETA-2*penalty)


if __name__ == "__main__":
    slope()
    density()
    spectral_inputs()
    spectral_sum()
    source_envelope()
    time_weight()
