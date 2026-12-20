"""Rational bounds for the constants in Wider-Contrast.tex."""
from fractions import Fraction as Q


def exp_bounds(x, n=42):
    """Positive series, then a geometric upper bound for omitted terms."""
    x = Q(x)
    assert 0 <= x < n+1
    total = term = Q(1)
    for k in range(1, n+1):
        term = term*x/k
        total += term
    ratio = x/(n+1)
    return total, total+term*ratio/(1-ratio)


def boxes():
    pi_lo, pi_hi = Q(31, 10), Q(22, 7)
    tau, a, H = Q(1, 64), Q(1, 128), Q(5, 16)
    assert H == Q(2, 16)+8*(a+tau)
    assert a+Q(1, 128) < Q(1, 32)
    h = Q(1, 8192)
    assert 4096*h == Q(1, 2)
    assert (4*pi_lo*h)**2*(h/H)**2/2 > Q(1, 10**13)
    assert 1/(a*tau) < 91**2
    assert 8*pi_hi*H**2*exp_bounds(2)[1]*91 < 2000
    # The cosine test on the central cube and Jensen in time.
    assert (1-(pi_hi/16)**2/2)**4 > Q(9, 10)
    assert Q(9, 10)/exp_bounds(6*pi_hi**2*(a+tau/2))[1] > Q(1, 3)
    assert H**2/(exp_bounds(8+Q(1, 20))[1]*(20*pi_hi)**2) > Q(1, 10**9)
    assert 1/H <= 2**2
    assert 16*exp_bounds(2+4*(a+tau)/H)[1] < 400
    assert 3*400*2000*10**13 < 10**20
    assert 3*10**13*10**9 < 10**23
    # The child lower ratio only affects a logarithm in the stopping proof.
    assert Q(2000, 10**19) <= Q(1, 500*10**13)
    assert Q(1, 3)-Q(1, 500) > Q(3, 10)
    retained = 4*pi_lo**2*a*tau*Q(3, 10)**2
    assert retained > Q(4, 10**4)
    ln10_hi = Q(461, 200)
    assert exp_bounds(ln10_hi)[0] > 10
    assert Q(4, 10**4) > 39*ln10_hi*Q(4, 10**6)
    assert exp_bounds((42+39)*ln10_hi*Q(4, 10**6))[1] < 2
    print("PASS  central mass, eigenfunction, stopping fraction and small-charge power")


def spectral():
    assert Q(1, 320)-Q(1, 400) >= Q(1, 4*10**8)
    assert 63**2 < 4000
    assert 2*(Q(1, 63)+Q(1, 4000)) <= Q(1, 30)
    assert Q(3, 4)+Q(1, 30)+Q(10, 7) <= Q(9, 4)
    assert Q(24**2, 10) > Q(9, 4)*24+Q(1, 4)
    assert (24+2*(2*24+1))*2 <= 250
    assert exp_bounds(Q(1, 4096))[1] < 2
    assert 250*32*2 <= 20000
    assert 4*10**8*48 <= 2*10**10
    assert Q(22, 7)*131072 < 644**2 and 645**4 < 2*10**11
    assert 20000*2*10**11*(10**32+200) <= 10**50
    assert (3*10**6)**2 == 900*10**10
    assert 5**2 >= 2*3**2 and (5*10**6)**2*4 == 1000*10**11
    assert 301*Q(461, 200) < 1000
    radius = 15*10**6
    volume = Q(22, 7)**2*radius**4/2
    gaussian = 2*Q(22, 7)**2*(9*10**11)**2
    assert volume+gaussian < 3*10**29
    print("PASS  tilt, reaction squares, resampling and integrated spectral bound")


def inverse():
    p = 1+Q(1, 4096)
    assert Q(1, 25)*(1+Q(3*55, 8)) <= Q(14, 15)**2
    assert Q(1, 55)+Q(3, 2) <= Q(8, 5)
    assert 15*Q(8, 5)*54/(4*25) <= 13
    assert Q(13, 7*54) < 1
    assert 2*Q(7*5, 4)**2 < 13**2
    b = 13*Q(141, 200)**27
    a, q, eta, lam = Q(11, 10), Q(1, 200), Q(1, 50), Q(722, 1000)
    assert 40*b**2+4*b+Q(1, 10**5) <= q
    assert a+q/eta <= Q(7, 5)
    assert p+2*q <= Q(7, 5)*lam
    assert (p+q)**2/(4*(2*lam-1))+a*q+q**2/eta <= 1
    gain = Q(1405, 1000)
    assert Q(1, 2) <= lam <= 1
    assert (Q(3, 2)+eta/2)/(Q(3, 2)-lam-eta/2) <= gain**2
    print("PASS  order 54, weighted integration, both shifts and quotient bound")
    return p, gain


def closing(p, gain):
    cutoff = Q(1, 10**17)
    assert 17*Q(461, 200) < Q(196, 5)
    assert exp_bounds(Q(196, 5)*(p-1))[1] < Q(101, 100)
    assert Q(101, 100)*(Q(49, 5)+2) <= Q(346, 100)**2
    assert exp_bounds(p-1)[1] <= Q(1001, 1000)
    early = 6*Q(1, 25)*3*10**29*Q(1001, 1000)*cutoff**2
    early /= 16*9*(p-1)*(2*(1-cutoff))**4
    assert early < Q(1, 250)**2
    factor = Q(346, 500)*gain
    assert factor < 1
    assert (1+gain)/(250*(1-factor)) <= Q(2, 5)
    print(f"PASS  time cutoff, squared norm and feedback {factor}")
    print(f"      bound for the final norm {(1+gain)/(250*(1-factor))} below 2/5")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    boxes()
    spectral()
    closing(*inverse())
    print("These checks do not establish the analytic estimates or the particle limit.")
