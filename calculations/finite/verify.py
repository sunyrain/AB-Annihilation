"""Check the ellipse, the two-sided coefficient enclosure and the contrast range.

Run from the repository root, with optional fresh quadrature and moment files.
The transcendental enclosures in this program use python-flint 0.9.0.
"""
import argparse
import csv
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod
from pathlib import Path

from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

ROOT = Path(__file__).resolve().parent
ODD = range(1, 128, 2)
EVEN = range(2, 33, 2)
ctx.prec = 128
PI = arb.pi()
MU = (2/PI).sqrt()
ZERO = arb(0)


def quadrature_error():
    """Enclose both slices of the Bernstein ellipse in Appendix C."""
    rho = arb(5)/4
    for j in range(32768):
        sn, cs = (PI*arb(2*j+1, 1)/65536).sin_cos()
        z = acb(2+(rho+1/rho)*cs, (rho-1/rho)*sn)/4
        assert abs(z) < arb("1.02") and abs(1-z) < arb("1.02")
        x = 1-z**2*(3-2*z)
        y = 1-z**4*(5-4*z)
        assert x.real > arb("-.0035") and (x*x).real > arb("-.0022")
        assert (x-x*x).real > arb("-.0035")
        assert y.real > arb("-.011") and (y*y).real > arb("-.011")
        for f in (x, y):
            assert abs(f) < arb("1.01") and abs(1-f*f) < arb("1.01")
    print("Bernstein ellipse enclosures passed.")
    assert arb("2.01")*arb("1.01")**(arb(3)*(127+32-2)/4) < 7
    assert arb(".989")**(-48) < 2
    assert 140*7*2*arb(3)/4*arb("8.1")**arb("2.5")*(3*15000+5*4600*arb("8.1")) < 10**13

    def df(n):
        return prod(range(n, 0, -2))

    cost = sum(Fraction(df(m-2)*df(n-3)*df(m+n-2*k-2),
                        factorial(k)*factorial(m-k)*factorial(n-k))
               for m in ODD for n in EVEN for k in range(1+min(m, n)))
    assert cost < 10**21
    err = 8*10**13*10**21*rho**(-464)/(1-1/rho)
    assert err < arb("0.000000001")
    print("Tensor Gauss error at most", err)
    return err


@cache
def central(h):
    return arb(comb(2*h, h))/4**h


@cache
def sig(i, j):
    """Matrix of multiplication by sign in the normalized Hermite basis."""
    if (i+j) % 2 == 0:
        return ZERO
    x, y = (i, j) if i % 2 else (j, i)
    l, h = (x-1)//2, y//2
    return (-1)**(l+h)*MU*(x*central(l)*central(h)).sqrt()/(x-y)


def moments(path):
    a, ip, par, v = {}, {}, {}, {}
    with path.open(encoding="ascii", newline="") as file:
        for expected, row in enumerate(csv.DictReader(file), 1):
            j = int(row["n"])
            assert j == expected, "Unexpected moment order"
            w = arb(row["w"])
            h = (j-1)//2
            expected_w = (2/PI)*central(h)/(2*h+1)
            if j % 2 == 0:
                expected_w /= j
            assert w.overlaps(expected_w)
            a[j] = (-1)**h*w.sqrt()
            ip[j] = arb(row["I"])
            par[j] = a[j]*((j % 2)-ip[j])
            v[j] = arb(row["orthogonal_variance"])
            assert v[j].overlaps(w*(arb(row["J"])-ip[j]**2))
            assert (par[j]**2).overlaps(arb(row["parallel_variance"]))
    assert len(v) == 128, "Expected 128 rows of moments"
    return a, ip, par, v


def radial(n, a, ip):
    """Projection of Y on h_(n-1)(X) times the independent radial variable."""
    lam = arb(4)/5
    gamma = (2*lam.sqrt()/(1+lam))**arb("1.5")

    def integrand(z, analytic):
        v = 1-z**4
        rt = (1+v).sqrt(analytic=analytic)
        base = z**3*rt*rt.sqrt(analytic=analytic)
        f = base**(n-1)*rt
        H = 2*lam.sqrt()/(1+lam+(lam-1)*v)
        c = n-1+2/(1+lam+(lam-1)*v)
        b = 1+c*v
        return 6*c*z**3*f*H*H.sqrt(analytic=analytic)/(b*b*b.sqrt(analytic=analytic))

    out = acb.integral(integrand, 0, 1)
    assert out.is_finite() and out.imag.contains(0) and out.real.rad() < arb("1e-24")
    return a[n]*arb(n).sqrt()*(gamma*ip[n]-out.real)/(1-gamma**2).sqrt()


def quadratic_trace(degree):
    """Weighted variance that cannot appear at the slice X=0.

    Project each even order on h_(i-2)(X) times one centered quadratic,
    then subtract the squared projection parallel to the slicing weights.
    """
    g = (2*arb(2).sqrt()/3)**(arb("1.5")+degree)
    weights = (7, -4, -2) if degree == 1 else (5, -2, -2)
    w = 61-40*g-20*g*g if degree == 1 else 31-12*g-18*g*g
    mass = (2*degree+1)/(w*PI)
    weighted, trace = ZERO, ZERO
    for j in range(64):
        def integrand(x, analytic):
            z = 1-x**4
            root = (1+z).sqrt(analytic=analytic)
            b = x**3*root*root.sqrt(analytic=analytic)
            h = (2*arb(2).sqrt()/(3-z)).sqrt(analytic=analytic)**(2*degree+3)
            prefactor = 4*x**3*root*b**(2*j+1)*z**(degree-1)*(1+z)**degree
            result = 0
            for k, coefficient in enumerate(weights):
                L = z*(2*j+2+k*(4/(3-z)-1))
                D = 1+L
                result += coefficient*h**k*(degree-3*L/2)/(D**(degree+2)*D.sqrt(analytic=analytic))
            return prefactor*result

        out = acb.integral(integrand, 0, 1, abs_tol=arb("1e-19"), rel_tol=arb("1e-19"))
        assert out.is_finite() and out.imag.contains(0) and out.real.rad() < arb("1e-15")
        value = out.real
        trace += central(j)*value
        weighted += (2*j+2)*central(j)*value**2
    return mass*(weighted-trace**2/(1-central(64)))


def conditional_upper(v, rc):
    """Subtract a radial direction and the two quadratic trace defects."""
    L = 128
    ce = ((2/PI)**3*(L+2)/L).sqrt()*(L+2)/(L+1)
    beta = arb("0.596")
    high = ce*(beta/(2*(L+1))+(1-beta**2)/(3*(L+1)**arb("1.5")))
    trace = sum(i*v[i] for i in range(2, L+1, 2))+high
    removed = sum(i*rc[i]**2 for i in range(2, L+1, 2))
    grad, hess = quadratic_trace(1), quadratic_trace(2)
    print("Weighted even variance at most", trace)
    print("Weighted radial projection", removed)
    print("Losses from the two quadratic directions", grad, hess)
    assert trace < arb(".2395") and removed > arb(".16888")
    assert grad > arb(".00590") and hess > arb(".00261")
    upper = arb(".8384")**2/PI + (arb(".2395")-arb(".16888")-arb(".00590")-arb(".00261"))/2
    assert upper < arb(".2549")
    print("Upper certificate for A", upper)


def lost_odd(v, cut=32):
    """Bound the discarded norm of sign times the nonscalar odd projection."""
    weights = {i: v[i].sqrt() for i in ODD}
    rowmax = {i: ZERO for i in ODD}
    for k in range(1, 128):
        low = [i for i in ODD if i >= k]
        rows = {i: [sig(i-k, j) for j in range(k % 2, cut+1-k, 2)] for i in low}
        # The x degrees i-k all have the same parity. The complementary
        # Gram matrix is the identity when k > cut.
        if k > cut:
            for i in low:
                rowmax[i] = rowmax[i].max(weights[i])
            continue
        for i in low:
            row = ZERO
            for j in low:
                gram = int(i == j)-sum((x*y for x, y in zip(rows[i], rows[j])), ZERO)
                row += abs(gram)*weights[j]
            rowmax[i] = rowmax[i].max(row)
    return sum(weights[i]*rowmax[i] for i in ODD).sqrt()


def lost_scalar(c, low, cut):
    return (sum(c[i]**2 for i in low)
            - sum(sum(sig(i, j)*c[i] for i in low)**2 for j in range(cut+1))).sqrt()


def lost_even(cut, par, v, rc):
    """Split off one radial direction before applying weighted Cauchy."""
    radial_inputs = {i-1: rc[i] for i in EVEN}
    known = lost_scalar(radial_inputs, radial_inputs.keys(), cut-1)
    factor = ZERO
    for k in range(1, 33):
        # At fixed perpendicular degree k, sign acts in the X coordinate.
        factor = factor.max(sum(
            (1-sum(sig(i-k, j)**2 for j in range(cut+1-k)))/i for i in EVEN if i >= k))
    residual = sum(i*(v[i]-rc[i]**2) for i in EVEN)
    return lost_scalar(par, EVEN, cut), (known**2+factor*residual).sqrt()


def proof_inputs(par, v, rc):
    # Squared tail bounds certified separately by tail/certify_tail.py.
    b = arb(".000020").sqrt(), arb(".000903").sqrt()
    y = arb(".000823").sqrt(), arb(".000059").sqrt()
    d = lost_scalar(par, ODD, 32), lost_odd(v)
    e = lost_even(127, par, v, rc)
    print("Lost norms (odd and even)", d, e)
    assert d[0] < arb(".02221") and d[1] < arb(".252")
    assert e[0] < arb(".12076") and e[1] < arb(".05214")
    error = sum(d[i]*y[i]+e[i]*b[i]+b[i]*y[i] for i in range(2))/MU
    assert error < arb(".00633")
    print("Relative tail error at most", error)

    # Inputs for the one-sided contrast bound.
    ynorm = (sum(v[i]+par[i]**2 for i in EVEN)+y[0]**2+y[1]**2).sqrt()
    lnorm = (sum(v[i]+par[i]**2 for i in ODD)+b[0]**2+b[1]**2).sqrt()
    print("Norm bounds for Y and the shifted adjoint L", ynorm, lnorm)
    assert ynorm < arb(".577") and lnorm < arb(".424")
    return error


def contrast_checks():
    """Rounded constants in the one-sided test and final amplitude gap."""
    assert arb("3.14159") < PI < arb("3.14160")
    assert arb(".79788") < MU < arb(".8")
    r = arb(1)/1000
    root = arb(2).sqrt()
    z, m = arb(".693"), arb(".8376")*MU
    var = z*z-m*m
    assert var > 0
    fourth = m**4 + 6*m*m*var + 8*root*m*var*var.sqrt() + 15*var**2
    assert fourth < arb(".354") and m+arb(755).root(6)*var.sqrt() < arb("1.5")
    assert arb(".577")/(1-root*r) < arb(".58")
    assert root*arb(".58") < arb(".83")
    assert 2*MU*z < arb("1.06")**2 and MU*z < arb(".745")**2
    assert 2*arb(".2549") < arb(".715")**2

    c = arb("1.5")
    assert 2*c*c.sqrt()*(-c).exp()/c.gamma() < arb(".93")
    assert z*z*arb(".93")/4*(9*arb(10).log()+2) < arb("2.54")
    assert (2*z+r*z*z)/2*(1-arb("1e-9"))**arb("-1.25") < arb(".70")
    assert arb("4.2")*arb("1e-9").sqrt() < arb(".000133")
    assert arb("1.5")**3*arb(".715")/6 < arb(".5")

    eps = arb("2e-12")
    assert 1+arb(".93")*(4-eps.log()) < 30
    assert MU*(39*arb(".0254")+45*arb(".0087")) < arb("1.11")
    assert arb("1.11")*arb(3).sqrt()*34 < 66
    assert arb("1.11")*arb(3).sqrt()*2 < 4
    assert (arb(3)/8).sqrt()+4*r < 1 and (arb(3).sqrt()/4+66*r)/2 < 1

    def bound(j):
        return MU*(2+(j+1)**2)*(-arb(j*j)/2).exp()

    assert sum(bound(j) for j in range(4)) + bound(4)*10/9 < 8
    assert 2*(-arb("4.5")).exp() < arb(".1")
    assert 4*(8*arb("1.5")*7*eps).sqrt() < arb(".000052")
    assert 2*arb(".58")*arb(".000052")/MU < arb(".000076")
    assert arb(".83")*(arb(".424")+root*arb("1.06")*r.sqrt())/MU < arb(".5")

    K = 32768
    mass = 2*K*(2*K+1)/(3*(PI*K).sqrt())
    assert MU/2*(arb(".354")*mass).sqrt() < 502
    tail = arb("1.5")/arb(2*K).sqrt() + MU*arb(".715")/(PI*(K-arb(".5"))).root(4)
    assert tail < arb(".038")
    assert root/MU*502*arb(".58") < 520
    assert root/MU*arb(".745")*arb(".038") < arb(".051")
    assert arb(".1712")-arb(5)/32-arb(".000133")-arb(".000076") > arb(".0147")
    assert 30*arb(".2399")+arb("2.54")+arb(".5")+arb("525.5")*r < arb("10.8")
    gap = arb(".0147")-arb("10.8")*r-arb(".051")*r.sqrt()
    assert gap > arb(1)/500
    print("Fourth moment bound for Z and high-degree norm bound for sign(X) Y", fourth, tail)
    print("Lower bound on (R - R_LC)/r^2 for 0 < |r| <= 1/1000", gap)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sum", nargs="?", type=Path, default=ROOT/"sum.txt")
    parser.add_argument("--moments", type=Path, default=ROOT.parent/"tail/intervals.csv")
    args = parser.parse_args()
    err = quadrature_error()
    quad = arb(args.sum.read_text(encoding="ascii").strip())
    assert quad.rad() < arb("1e-20")
    assert arb("-.047475537") < quad < arb("-.047475536")
    base = 2/PI*(quad+arb(0, err.upper()))
    a, ip, par, v = moments(args.moments)
    shift = sum(a[m]*par[n]*sig(m, n) for m in ODD for n in EVEN)/MU
    finite = base+shift
    print("Unshifted, shift, sum", base, shift, finite)
    assert arb("-.032076365") < shift < arb("-.032076364")
    assert arb("-.062301") < finite < arb("-.062300")
    rc = {i: radial(i, a, ip) for i in range(2,129,2)}
    conditional_upper(v, rc)
    loss = proof_inputs(par, v, rc)
    print("Lower and upper certificates for B", finite-loss, finite+loss)
    assert finite-loss > arb("-.0687") and finite+loss < arb("-.0559")
    assert Fraction(".2399") - Fraction(".0687") == Fraction(".1712")
    assert Fraction(".2549")-Fraction(".0559") == Fraction(".199")
    contrast_checks()
    print("Checked 0.1712 < kappa < 0.199 and the one-sided contrast estimate.")


if __name__ == "__main__":
    main()
