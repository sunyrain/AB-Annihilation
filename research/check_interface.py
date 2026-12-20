"""Enclose the profile and the p=1,2 constants of Equal-Interface.tex using Arb."""
from flint import arb, ctx


def solve(initial, value=None):
    """Continue to 16 with Cauchy bounds on radius 1/8 and step 1/32."""
    n = 96
    h = arb(1)/32
    t = arb(0)
    q, v = initial, arb(-1)
    area = square = weighted = mass = arb(0)
    b, db = value, arb(0)
    tail = arb(0, 8*arb(4)**(-n))
    dtail = arb(0, 128*n*arb(4)**(-n))
    itail = arb(0, 12*h*arb(4)**(-n))
    # Series q, q', q^2 on every step through powers < n.
    for _ in range(512):
        assert abs(q) < 2 and abs(v) < 2 and 0 <= t < 16, (t, q, v)
        assert q > -1 and (t > 1 or q > arb(1)/3)
        a = [q, v]
        if value is not None:
            assert abs(b) < 2 and abs(db) < 2, (t, b, db)
            e = [b, db]
        sq = []
        for k in range(n):
            b = 2*sum(a[j]*a[k-j] for j in range((k+1)//2))
            if k % 2 == 0:
                b += a[k//2]*a[k//2]
            sq.append(b)
            c = t*a[k]+b/2+(a[k-1] if k else 0)
            a.append(c/((k+1)*(k+2)))
            if value is not None:
                f = sum(a[j]*e[k-j] for j in range(k+1))
                f += t*e[k]+(e[k-1] if k else 0)
                f -= (1-k)*a[k]-t*(k+1)*a[k+1]
                e.append(f/((k+1)*(k+2)))
        f = v0 = i1 = i2 = g = u0 = im = iw = arb(0)
        for k in range(n-1, -1, -1):
            f = h*f+a[k]
            v0 = h*v0+(k+1)*a[k+1]
            i1 = h*i1+a[k]/(k+1)
            i2 = h*i2+sq[k]/(k+1)
            if value is not None:
                g = h*g+e[k]
                u0 = h*u0+(k+1)*e[k+1]
                im = h*im+e[k]/(k+1)
                x2 = t*t*a[k]+(2*t*a[k-1] if k else 0)+(a[k-2] if k > 1 else 0)
                iw = h*iw+x2/(k+1)
        if value is not None:
            b, db = g+tail, u0+dtail
            mass += h*im+itail
            weighted += h*iw+100*itail
        q, v = f+tail, v0+dtail
        area += h*i1+itail
        square += h*i2+itail
        t += h
    assert t == 16
    return q, v, area, square, b, mass, weighted


def check():
    ctx.prec = 260
    lo = arb("1.090708193680820897279508183805255985")
    hi = arb("1.090708193680820897279508183805255986")
    assert lo < hi
    low = solve(lo)[0]
    high = solve(hi)[0]
    assert low < 0 and high > 0
    print("q(16) for the bracketing trials:", low, high, flush=True)
    qstart = lo.union(hi)
    lower = arb("0.67423488903515389809433435483694")
    upper = arb("0.67423488903515389809433435483698")
    d1 = solve(qstart, lower)[4]
    d2 = solve(qstart, upper)[4]
    maxd = 200*arb(-40).exp()
    print("D(16) trials and upper bound:", d1, d2, maxd, flush=True)
    assert d1 < 0 and d2 > maxd
    q, v, area, square, _, mass, weighted = solve(qstart, lower.union(upper))
    print("q(16) and q'(16) in the bracket:", q, v)
    # At 16, q(16) <= q(0) exp(-128/3) and q'/q <= -4 thereafter.
    maxq = hi*(-arb(128)/3).exp()
    assert high > 2*(-arb(128)/3).exp()
    full = [2*(area+arb(0, maxq/4)), 2*(square+arb(0, maxq**2/8))]
    var = 1/(8*arb.pi())**2
    density = 1/(2*arb.pi()*var).sqrt()
    constants = []
    for p, value in enumerate(full, 1):
        r = arb(p+1)/3
        coeff = density*(var/2)**r*(2+r).gamma()*value
        print(f"p={p} I_p = {value}, C_p = {coeff}")
        constants.append(coeff)
    print("Coefficient in k_* c_4 / sigma:", constants[0]/2)
    print("Root mean square coefficient:", constants[1].sqrt())
    # Beyond 16 the exponents have slopes at least 15/4 and 4.
    int_d = 2*(mass+arb(0, maxd*4/15))
    int_w = 2*(weighted+arb(0, maxq*(arb(256)/4+arb(32)/16+arb(2)/64)))
    second = density*(var/2)**(arb(1)/3)*(arb(7)/3).gamma()*(143*int_d/140-229*int_w/700)/2
    print("Integral of D, weighted q:", int_d, int_w)
    print("Second coefficient in k_* c_4 / sigma:", second)
    assert (full[1]-2*(1-qstart*qstart*qstart/3)).contains(0)
    for result, left, right in (
        (full[0], "1.90250941404403", "1.90250941404404"),
        (full[1], "1.13496342991870", "1.13496342991871"),
        (int_d, "2.3922489595303", "2.3922489595305"),
        (int_w, "1.9368626432500", "1.9368626432501"),
        (constants[0]/2, "0.12279695088324", "0.12279695088325"),
        (constants[1].sqrt(), "0.13422272052", "0.13422272053"),
        (second, "0.99934059186", "0.99934059187"),
    ):
        assert arb(left) < result < arb(right)
    print("PASS profile shooting, 4 integral enclosures and 3 coefficients")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    check()
