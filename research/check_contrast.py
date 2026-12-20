"""Outward-rounded scalar checks for Contrast-Gap.tex.

Uses the 128 moments from the audited main manuscript. The analytic proofs,
the prior moment certification and the stochastic inputs are not replaced here.
"""
import argparse
import csv
from pathlib import Path

from flint import arb, ctx

ctx.prec = 160
pi = arb.pi()
mu = (2/pi).sqrt()
r0 = arb(1)/100
cap = arb(11)/5
sqrt = lambda x: arb(x).sqrt()


def check_moments(path):
    """Compute bounds for the two directions of the heat operator."""
    y = l = ls = future = arb(0)
    with path.open(encoding="utf-8") as file:
        rows = list(csv.DictReader(file))
    assert len(rows) == 128
    central = arb(1)
    for n, row in enumerate(rows, 1):
        assert int(row["n"]) == n
        w, i, j = (arb(row[key]) for key in ("w", "I", "J"))
        if n % 2:
            assert w.overlaps(2/pi*central/n)
            norm = w*(1-2*i+j)
            assert norm > 0
            l += n*norm
            ls += arb(n)**arb(".7")*norm
            future += n*w*(1-i+arb(1)/n)
        else:
            assert w.overlaps(2/pi*central/(n-1)/n)
            y += n*w*j
            central *= arb(n-1)/n

    base = (2/pi)**arb("1.5")
    assert base*sqrt(129)/sqrt(128) < arb(".512")
    assert base*130/129*sqrt(130)/sqrt(128) < arb(".52")
    y += arb(".52")*arb("1.016")/sqrt(129)
    assert y < arb(".961")**2

    def tail(k, c):
        return arb(".256")*(arb(".596")*((arb(2*k)/128).log()+1)
                            + c*(2/sqrt(128)-4/(3*sqrt(2*k))))

    l += tail(10000, arb("1.51"))
    future += tail(30000, arb(1))
    assert l < arb("1.32")**2
    assert future < arb("1.64")**2
    ls += arb(".256")*(arb(".596")*arb(128)**arb("-.3")/arb(".3")
                      + arb("1.51")*arb(128)**arb("-.8")/arb(".8"))
    central = arb(1)
    row = arb(0)
    for j in range(1000):
        row += central/arb(2*j+1)**arb(".7")
        central *= arb(2*j+1)/(2*j+2)
    row += arb(2)**arb("-.7")*arb(999)**arb("-.2")/(arb(".2")*sqrt(pi))
    assert ls < arb(".518") and row < arb("2.756")
    assert (arb(".518")*arb("2.756")).sqrt()*((cap*r0)**2/2).exp() < arb("1.20")
    print("PASS weighted norms of Y, L and (I+T)S:", y.sqrt(), l.sqrt(), future.sqrt())
    print("PASS conditional L rows:", ls, row)


def check_trial():
    """Eigenvalues, moment bounds, clipping and the conditional Gaussian polynomial."""
    mean = arb(".8376")*mu
    eigen = []
    for ell, a, b, c, coef in [(1, 7, -2, -2, ".0254"), (2, 5, -1, -2, ".0087")]:
        g = (2*sqrt(2)/3)**(arb("1.5")+ell)
        tr = a+c+2*b*g
        det = (a*c-b*b)*(1-g*g)
        for sign in [-1, 1]:
            eigen.extend([mu*arb(coef)*(tr+sign*sqrt(tr*tr-4*det))/2]*(2*ell+1))
    assert all(abs(x) < arb(".062") for x in eigen)
    a = mean-sum(eigen)
    variance = 2*sum(x*x for x in eigen)
    second = mean**2+variance
    fourth = (mean**4+6*mean**2*variance+32*mean*sum(x**3 for x in eigen)
              +48*sum(x**4 for x in eigen)+3*variance**2)
    assert variance < arb(".0331")
    assert arb(".4796") < second < arb(".48")
    assert fourth < arb(".308") < arb(".556")**2
    assert sqrt(arb(".308")*arb(".48")) < arb(".385") < arb(".621")**2

    def mgf(t, b):
        result = (t*(a-b)).exp()
        for x in eigen:
            result /= sqrt(1-2*t*x)
        return result

    up, down = mgf(7, cap), mgf(-14, arb(0))
    assert up < arb(".000156") and down < arb(".00185")
    e = arb(".0027")
    assert 4*arb(-2).exp()*(arb(".000156")/49+arb(".00185")/196) < e*e
    assert arb(".665") < mean-e and mean+e < arb(".672")
    err = arb(".176")
    assert sqrt(2*(arb(".2549")-arb(".2399")))+e < err
    gain = arb(".2399")-sqrt(arb(".03"))*e-e*e/2
    assert gain > arb(".23942")
    projection = (arb(".48")*(arb(".0008")*mu+e) +
                  sqrt(arb(".308")-(sqrt(arb(".4796"))-e)**4)*err)
    assert projection < arb(".0521")
    assert 2*mu*(cap*err**2+arb(".0521")+arb(".385")/3) < arb(".631")**2
    assert sqrt(2*mu*arb(".672")) < arb("1.036")
    assert sqrt(mu*arb(".672")) < arb(".733")
    assert sqrt(arb(".5098")-arb("1.8")*arb(".83768")*mu+arb(".81")) < arb(".342")
    # Polynomial upper bound by a positive multiple of 1 + x/2 + x^2/8.
    assert mean+arb(".062") < arb(".731")
    assert 4*arb(".062")**2 < arb(".0154")
    c = arb(".731")**2+arb(".0331")
    assert 2*arb(".731")*arb(".062")+arb(".0154") < c/2
    assert arb(".062")**2 < c/8
    assert arb(".399")*c < arb(".227")
    print("PASS clipping and gain:", up, down, gain)
    print("PASS weighted cross moment:", projection)


def check_crossing():
    """Crossing at the sign switch, near and far heat intervals."""
    assert arb(".7978") < mu < arb(".798")
    assert sqrt(15)/4/(1-r0/5)**arb("1.75") < 1
    assert arb("1.5")/(2-r0/5)*(2/(2-r0/5))**arb("1.5") < arb(".8")
    assert 2/sqrt(pi)*(arb(".5")+arb("-1.5").exp()) < arb(".817")
    near = 2*cap*sqrt(arb(".227")*arb(".399"))*2/sqrt(pi*5)
    far = 2*cap*arb(".227")*arb(".817")/3
    assert near+far*sqrt(5) < arb("1.29")
    assert arb(".8")*arb(".24")/5+far+cap*arb(".556")*arb(".715")/6 < arb(".46")
    assert arb(".24")+arb("1.29")*sqrt(r0)+arb(".46")*r0 < arb(".374")
    assert (2*(3*arb(".48"))**arb(".25")+r0*arb(".621"))*3/(1-r0*r0/100)**arb("1.25")/10 < arb(".68")
    error = sqrt(2*mu)*r0*(arb(".93")*arb(".621")*(2*(10/r0).log()+2)/sqrt(3)+arb(".68"))
    assert error < arb(".076")
    print("PASS crossing correction and regression error:", near, far, error)


def check_gap():
    """Bounds increasing with r after the positive linear term is combined."""
    def weight(a, b, k):
        return sqrt((arb(a)*r0**2)**2*(4*k-1)/(3*sqrt(pi*k)) + arb(b)**2*r0/(2*k))

    assert 3/(2*sqrt(2)) < arb("1.061")
    assert 1/sqrt(2) < arb(".708")
    assert arb(".399")*arb(".556") < arb(".222")
    assert mu*(cap**2*arb(".176")/2+cap*arb(".556")/6) < arb(".504")
    assert arb(".631")/sqrt(2) < arb(".447")
    weight_l = weight(".504", ".447", 10000)
    weight_d = weight(".222", ".733", 30000)
    loc = arb("1.20")*sqrt(arb(".399")*cap*r0)
    assert loc < arb(".113")
    k = 30000
    jump = sqrt(2*sqrt(k/pi)+2*k/sqrt(pi*(k-arb(".5"))))
    assert jump < arb("19.8")
    q = weight_d*(arb("1.061")*(arb(".961")+mu*arb(".342")*arb("19.8"))+arb(".9")*arb("1.64"))
    assert q/mu < arb(".00406")
    assert arb(".9")*arb(".665")*(1-(cap*r0)**2/2) > arb(".598")
    assert weight_l*arb("1.32")/mu < arb(".00090")
    assert arb(".113")*arb(".076")*sqrt(r0)/mu < arb(".00108")
    eta = arb(".707")
    res = arb("1.061")*(arb(".577")+eta*sqrt(r0))/(1-arb("1.061")*r0)
    assert res < arb(".695")
    middle = arb(".708")*arb("1.036")*eta/mu
    assert middle < arb(".651")
    end = (arb(".424")*arb("1.061")*(eta*sqrt(r0)+r0*arb(".695"))+
           arb("1.061")*arb("1.036")*sqrt(r0)*arb(".695")+
           sqrt(2)*arb(".113")*arb("1.061")*arb(".577"))/mu
    assert end < arb(".263")
    # The order-six binomial term of R_LC^2 contributes 21/128.
    assert arb(21)/256+4*r0*r0/(1-r0*r0) < arb(".1")
    gap = (arb(".23942")-arb(".0687")-arb(5)/32-arb(".1")*r0*r0
           -(arb(".374")+arb(".651")-arb(".598")+arb(".263"))*r0
           -arb(".00406")-arb(".00090")-arb(".00108"))
    assert gap > arb(".001")
    print("PASS projected errors:", q/mu, weight_l*arb("1.32")/mu)
    print("PASS energy and parity estimates:", middle, end)
    print("PASS (R - R_LC)/r^2 exceeds", gap, "for 0 < |r| <= 0.01")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moments", type=Path,
                        default=Path(__file__).resolve().parents[1]/"calculations/tail/intervals.csv")
    check_moments(parser.parse_args().moments)
    check_trial()
    check_crossing()
    check_gap()
