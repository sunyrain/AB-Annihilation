"""Certify the heat-potential and amplitude comparison addendum. Requires python-flint 0.9.0."""
from pathlib import Path
from math import comb, factorial
from argparse import ArgumentParser
import csv
import os
import sys
import subprocess
from tempfile import TemporaryDirectory
from flint import arb as R, acb, ctx

if not __debug__:
    raise RuntimeError("Disable -O and PYTHONOPTIMIZE")
HERE = Path(__file__).resolve().parent
REFERENCE = HERE / "reference"
ctx.prec = 128
pi = R.pi()
mu = (2/pi).sqrt()
e = R(1).exp()
zero = R(0)
one = R(1)
m = R(".8376")*mu


def check(name, value, lo=None, hi=None):
    if lo is not None:
        assert value > R(lo), (name, value, ">", lo)
    if hi is not None:
        assert value < R(hi), (name, value, "<", hi)
    print(f"{name}  {value.str(15)}")


def chaos_row(n):
    """Return w, I, J with the forward or adjoint formula of AB v2 (58)."""
    j = (n-1)//2
    w = (2/pi)*comb(2*j, j)/4**j/(2*j+1)
    if n % 2 == 0:
        w /= n

    def pair(x, analytic):
        v = 1-x**4
        a = 1+n*v
        f = (x**3*(1+v).sqrt(analytic=analytic).sqrt(analytic=analytic)**3)**(n-1)
        k = (6*n)*x**3*f*(1+v).sqrt(analytic=analytic)/a**2/a.sqrt(analytic=analytic)
        if n % 2:
            z = a/(1+n)
            r = 1+(z+4*z**2-8*z**3)/3
        else:
            z = a/(n*(1+v))
            t = z.sqrt(analytic=analytic)
            r = 1+z*(1+2*t)/(3*(1+t)**2)
        return k*(1+acb(0,1)*r)

    out = acb.integral(pair, 0, 1, depth_limit=256)
    assert out.real.is_finite() and out.imag.is_finite()
    assert out.real.rad() < R("1e-10") and out.imag.rad() < R("1e-10")
    return w, out.real, out.imag


def verify_chaos(through):
    assert through >= 128 and through % 2 == 0
    with (REFERENCE/"intervals.csv").open(encoding="ascii") as f:
        v2 = {int(row["n"]): tuple(R(row[k]) for k in ("w", "I", "J"))
              for row in csv.DictReader(f)}
    assert set(v2) == set(range(1,129))
    dl = ds = dv = dl_perp = l_perp = dx = dxx = zero
    print(f"Integrating the first {through} Hermite orders, comparing 1..128 with v2.")
    for n in range(1, through+1):
        if n == 129:
            ctx.prec = 80
        w,i,j = chaos_row(n)
        if n <= 128:
            assert all(a.overlaps(b) for a,b in zip((w,i,j),v2[n])), n
        if n % 2:
            ds += n*w*(1-i+one/n)
            dl += n*w*(1-2*i+j)
            dl_perp += (n-1)*w*(j-i*i)
            l_perp += w*(j-i*i)
        else:
            dv += n*w*(1-2*i+j)
            dx += w*(n*(1-i)**2+(n-1)*(j-i*i))
            dxx += (n-1)*w*(n*(1-i)**2+(n-2)*(j-i*i))
    ctx.prec = 128
    N = R(through)
    check("I_n deficit factor", R(".75")*R(".25").gamma()/(R(".75")-1/N)**R(".25"), hi=3)
    check("odd Wallis factor", mu**3*((N+1)/N).sqrt(), hi=".511")
    check("even Wallis factor", mu**3*((N+2)/N).sqrt()*(N+2)/(N+1), hi=".520")
    # Midpoint-integral upper bound on each parity separately.
    def tail(p):
        return N**(1-p)/(2*(p-1))
    t = R(".511")*(3*tail(R("1.25"))+R("1.51")*tail(R("1.5")))
    dl += t
    dl_perp += t
    l_perp += t/N
    ds += R(".511")*(3*tail(R("1.25"))+tail(R("1.5")))
    dv += R(".520")*(3*tail(R("2.25"))+tail(R("2.5")))
    dx += R(".520")*(3*tail(R("2.25"))+tail(R("2.5")))
    dxx += R(".520")*(3*tail(R("1.25"))+tail(R("1.5")))
    check("D(LS) upper", dl.sqrt(), hi="1.301")
    check("D(CS) upper", ds.sqrt(), hi="1.590")
    check("D(C|X|) upper", dv.sqrt(), hi=".525")
    trace = ((l_perp*(dl_perp+l_perp/2)).sqrt()/(mu/2)).sqrt()
    check("LS(0) trace upper", trace, hi="1.08")
    check("d_X V trace upper", ((dx*(dxx+dx/2)).sqrt()/(mu/2)).sqrt(), hi="1.16")
    return dl.sqrt(), ds.sqrt(), dv.sqrt(), trace


def trial_and_crossing():
    # Eigenvalues of mu*c*C*S; the two groups have multiplicity 3 and 5.
    eig=[]
    for l,c,x,y,z in ((1,".0254",7,-2,-2),(2,".0087",5,-1,-2)):
        g = (2*R(2).sqrt()/3)**(R("1.5")+l)
        tr,det = x+z+2*y*g,(x*z-y*y)*(1-g*g)
        vals = [mu*R(c)*(tr+sgn*(tr*tr-4*det).sqrt())/2 for sgn in (1,-1)]
        print(f"eigenvalues group {l}", *(x.str(12) for x in vals))
        eig.extend(vals*(2*l+1))
    assert all(R("-.0305") < a < R(".062") for a in eig)
    k=[zero,m] + [2**(j-1)*factorial(j-1)*sum(a**j for a in eig) for j in range(2,7)]
    moments=[one]
    for n in range(1,7):
        moments.append(sum(comb(n-1,j-1)*k[j]*moments[n-j] for j in range(1,n+1)))

    def mgf(t):
        out=(t*(m-sum(eig))).exp()
        for a in eig:
            assert 1-2*t*a>0
            out/=(1-2*t*a).sqrt()
        return out

    def tails(t,u):
        # Pick the three equal gradient eigenvalues with the sign of t.
        a=eig[0] if t>0 else eig[1]
        density=(1-2*t*a)*mu/(2*e.sqrt()*abs(a))
        return [mgf(t)*(-t*u).exp()*density*factorial(j)/abs(t)**(j+1) for j in range(7)]
    pos,neg=tails(R("7.2"),2),tails(R("-14.3"),0)
    err=(pos[2]+neg[2]).sqrt()
    check("clipping L2 loss",err,hi=".00167")
    LB=(0,".6682",".4793",".3690")
    UB=(0,".6685",".480",".371",".308",".277",".271")
    for n in range(1,7):
        lo=moments[n]-sum(comb(n,j)*2**(n-j)*pos[j] for j in range(1,n+1))
        if n%2==0:
            lo-=neg[n]
        hi=moments[n]+(neg[n] if n%2==1 else zero)
        if n<=3:
            check(f"moment {n} lower",lo,lo=LB[n])
        check(f"moment {n} upper",hi,hi=UB[n])
    check("baseline residual", (2*(R(".2549")-R(".2399"))).sqrt(),hi=".174")
    check("clipped residual", (2*(R(".2549")-R(".2399"))).sqrt()+err,hi=".175")
    check("clipped gain lower",R(".2399")-R(".174")*err-err**2/2,lo=".23960")
    check("slice centered at m", (2*R(".2549")-2*m*mu*R(".83768")+m*m).sqrt(),hi=".253")
    check("slice mean lower",mu*R(".83768"),lo=".6682")
    check("slice mean upper",mu*R(".8384"),hi=".6691")
    check("mean", m,lo=".668",hi=".669")
    check("conditional first absolute moment",mu*(m+R(".062"))+err,hi=".587")

    # Piecewise choices of exponential tilt t on [i/10,(i+1)/10).
    tilts=(250,265,285,305,335,370,415,460,505,540,575,600,625,645,660,670,680,690,700,705)
    total=zero
    for n,num in enumerate(tilts):
        t=R(num)/100
        norm=mgf(t)*(1+2*R(".0305")*t).sqrt()
        for i in range(20*n,20*(n+1)):
            y=R(i)/200
            z=(y+2/t+(y*y+4/(t*t)).sqrt())/2
            total += norm*z*(z-y)*(-t*z).exp()
    check("tilted layer integral",mu*total/200,hi=".210")

    # Affine comparison for h <= .0015. Remainder by second-order Taylor.
    h=R(".0015")
    assert (one/75)**(R(4)/3)/3 < h
    rv=R(15)/8/(1-h)**R("3.5")-R(3)/8
    rb=R(3)/8/(1-h*h/4)**R("2.5")
    small=(R("1.5")*rv).sqrt()*R(".587")+(one/75)*R(".480")*(R("1.5")*rb).sqrt()
    check("affine error factor",small,hi=".9")
    tail=2*R(".210")*(R(".5")+R("-1.5").exp())/R("1.5").gamma()
    check("long heat interval factor",tail,hi=".344")
    check("crossing power 4/3", (R(".9")/3+R(".344")*R(3).sqrt())*3/7,hi=".39")
    check("crossing power 2",R(".344")*R("4.25")/3+R(".715")*R(".271").sqrt()/6,hi=".56")



def budget(denominator, gap, limits=None):
    # All displayed bounds on costs increase with the endpoint r.
    print(f"Interval 0 < |r| <= 1/{denominator}")
    r=one/denominator
    q=3/R(8).sqrt()
    M=R(2)
    DL,DS,DV,tr,HX=map(R,("1.301","1.590",".525","1.08","1.16"))
    e0=R(".175")
    m1,m2,m3=map(R,(".6682",".4793",".369"))
    M1,M2,M3,M4,M5=map(R,(".6685",".480",".371",".308",".277"))
    cross=R(".39")*r**(one/3)+R(".56")*r

    # Odd pairing via the integral of exp(-x)/sqrt(2*sinh(t*x)).
    H=(mu*M3/3).sqrt()
    jump=(2*mu*(M1*M3/3).sqrt()*(pi/2).sqrt()).sqrt()
    check("jump sum/r",jump,hi=".76")
    odd=q*R(".253")*jump+r.sqrt()*H*(m*DS+q*DV)/mu

    # Bounds on f and f-r*delta/2, in units sqrt(2*mu*r^3).
    center=R("1.5")
    var=M4-3*m3+center**2*M2-(center*m1-M2)**2
    assert center*m1>M2
    b=M3/3-center*m2/2+M*2*R(".2549")+(center-2*M)*R(".23960")
    b+=e0*var.sqrt()+R(".001")*(center*M1-m2)
    smoothing=r*(HX*(M**3/3).sqrt()+(M3/3).sqrt())
    U=b.sqrt()+smoothing
    V=(b+M1/4-R(".23960")).sqrt()+smoothing
    w=(R(".577")+(2*mu*M3*r/3).sqrt())/(1-q*r)
    check("f uncentered",U,hi=".55")
    check("f centered",V,hi=".43")
    check("W_sigma/r",w,hi=".65")

    # ||I-1.6C||^2 from the exact affine norm.
    K=(9*(1+R(".6")**2)+2*R(".6"))/8
    norm2=(K+(K*K-4*R(".6")**2).sqrt())/2
    check("affine adjoint cost",(norm2-1)/R("3.2"),hi=".134")
    cd=(V+q*w*(r/(2*mu)).sqrt())**2/R(".8")+R(".134")*M1

    L=DL*(r/mu).sqrt()*(M**R("1.5")*e0/R(3).sqrt()+M5.sqrt()*(one/R(20).sqrt()+r*(R(2)/15).sqrt()))
    L+=HX*r*M**2*(tr/2+R(".4")*DL*(r*M/mu).sqrt())
    tail=R(".424")*q*(U*(2*mu*r).sqrt()+r*q*w)/mu
    tail+=(mu*M*r).sqrt()*(tr+DL*(r*M/(2*mu)).sqrt())*q*R(".577")/mu
    check("Lee-Cardy r^4 coefficient upper",4*R(21)/1024/(1-r*r),hi=".085")

    base=R(".23960")-R(".0687")-R(5)/32
    costs=(cross,odd,cd,L,tail)
    for j,x in enumerate(costs):
        check(f"cost {j+1}/r",x,hi=limits[j] if limits else None)
    check("total coefficient of r loss",sum(costs))
    check("normalized gap lower",base-r*sum(costs)-R(".085")*r*r,lo=gap)
    if limits:
        check("gap after outward rounding",base-r*sum(map(R,limits))-R(".085")*r*r,lo=gap)


def check_reference(rebuild_mixed, workers):
    """Recompute all v2 scalar quadratures and check the mixed-term input."""
    env = dict(os.environ, AB_WORKERS=str(workers), PYTHONDONTWRITEBYTECODE="1")

    def run(name, *args, output=None):
        print(f"Checking reference/{name}", flush=True)
        subprocess.run([sys.executable, "-B", REFERENCE / name, *args],
                       env=env, check=True, stdout=output)

    with TemporaryDirectory() as directory:
        folder = Path(directory)
        run("slice.py")
        run("tail.py", "--out", folder)
        old = REFERENCE / "intervals.csv"
        new = folder / "intervals.csv"
        with old.open(encoding="ascii", newline="") as a, new.open(encoding="ascii", newline="") as b:
            first, second = csv.reader(a), csv.reader(b)
            assert next(first) == next(second)
            for n, (u, v) in enumerate(zip(first, second, strict=True), 1):
                assert len(u) == len(v) == 6 and u[0] == v[0] == str(n)
                assert all(R(x).overlaps(R(y)) for x, y in zip(u[1:], v[1:]))
            assert n == 128
        print("All 128 reference moment rows overlap.", flush=True)
        mixed = REFERENCE / "sum.txt"
        if rebuild_mixed:
            fresh = folder / "sum.txt"
            with fresh.open("w", encoding="ascii") as stream:
                run("quadrature.py", output=stream)
            a = R(mixed.read_text(encoding="ascii").strip())
            b = R(fresh.read_text(encoding="ascii").strip())
            assert a.is_finite() and b.is_finite() and a.overlaps(b)
            print("The recomputed 232 by 232 sum overlaps the reference ball.", flush=True)
            mixed = fresh
        else:
            print("Using the supplied mixed sum. Choose --full to regenerate it.", flush=True)
        run("mixed.py", mixed, "--moments", new)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--new-only", action="store_true",
                      help="Check only the new estimates, taking the v2 input inequalities as given.")
    mode.add_argument("--full", action="store_true",
                      help="Also rebuild the 232 by 232 tensor quadrature. This can take hours.")
    parser.add_argument("--workers", type=int, default=1, help="Worker count for --full only.")
    parser.add_argument("--through", type=int, default=128,
                        help="Even cutoff at least 128 for the new derivative estimates.")
    args = parser.parse_args()
    if args.through < 128 or args.through % 2 or args.workers < 1:
        parser.error("An even cutoff >= 128 and a positive worker count are required.")
    if not args.new_only:
        check_reference(args.full, args.workers)
    print("Checking the addendum.", flush=True)
    verify_chaos(args.through)
    trial_and_crossing()
    budget(100,".005",(".0897",".2673",".3250",".0880",".1561"))
    budget(75,".001",(".1000",".2772",".3433",".1076",".1841"))
    print("PASS. Gap divided by r^2 exceeds .005 through 1/100 and .001 through 1/75.")


if __name__ == "__main__":
    main()
