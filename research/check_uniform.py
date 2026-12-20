"""Rational checks for Uniform-Entrance.tex. No simulation or PDE test.

All inequalities below use exact fractions. The only transcendental facts
used in passing from the paper to these comparisons are 3 < pi < 22/7,
8/3 < exp(1) < 11/4, 1-x <= exp(-x) <= 1 for x >= 0, and elementary log bounds.
"""
from fractions import Fraction as Q

PILO, PIHI = Q(3), Q(22, 7)
ELO, EHI = Q(8, 3), Q(11, 4)


def heat_and_boxes():
    # At first contact z has mean and variance three.
    assert Q(1, 7)*(2*3+1) == 1  # The positive-part estimate is strict.
    assert Q(7,6)*(2+Q(2,7)) < 3
    tau, h, c, H = Q(1,128), Q(1,64), Q(1,16), Q(3,16)
    assert Q(1,32)-tau > Q(1,128)
    assert H == 2*c+8*tau
    assert (4*PILO*h)**2*(1-48*h)*(h/H)*(1-6*tau/H) > Q(1,2000)
    assert (4*PIHI*H)**2*EHI**2/(2*PIHI*tau) < 900
    assert H/(EHI**7*(20*PIHI)**2) > Q(1,10**9)
    assert Q(1,2)**2*3/H == 4 and 2+6*tau/H < 3
    assert 1/(4*EHI**3*2000*900) > Q(1,10**9)
    assert 900*2000 < 2*10**6 and Q(1,4*(2*10**6)**2) > Q(1,10**14)
    assert ELO**3 > 10 and EHI < 4
    assert 10*3 <= 100 and Q(3,10**14) <= Q(1,2)


def normalized_rates():
    # Gaussian tail from (8) of the band note, then division by epsilon.
    assert 2*32*EHI*(40*PIHI)**2/(4*PILO**2) < 10**6
    assert 640*10**17 <= 10**20
    assert 10**5+8 <= 10**6
    # Tilted adjoint. sqrt(2) < 17/12.
    t = Q(17,12)
    assert t**2 > 2 and 32-Q(7,6) > Q(7,6)**2
    assert (Q(1,3)+t)/(Q(1,2)-t/3) <= 63
    assert 2*(t*63+1) <= 181
    assert (63+181)**32*EHI < 300**32
    assert 32*300*t < 20000


def heat_transform_and_product():
    # Kernel cancellation, weak bound, interpolation.
    assert Q(8,9)*5*(6+2*2) < 45
    assert 2*45+2*10+24 < 200
    assert 2**17+4*64+2*400 < 2**18
    assert (6*2**18+12)**2 < 2**45
    assert Q(7,8)*Q(1,2)+Q(1,8)*Q(1,3) == Q(23,48)
    assert Q(15,8) < 2 and 1/(1-Q(4,7)) < 3
    # Weighted smoothing and the cutoff. exp(2)<(11/4)^2.
    assert EHI**4 < (20*2*PILO)**2*(Q(1,64)-Q(1,256))
    assert 80*PIHI < 16**2
    assert 20*512*4*2*17**4 < 10**12
    assert Q(1,2)+Q(1,48) == Q(25,48)
    # Integrating the L^(48/47) gradient in time uses
    # (1/2 + 2/48)*48/47 = 26/47.
    assert (Q(1,2)+Q(2,48))*Q(48,47) == Q(26,47)
    assert 4*2*Q(47,21) < 100
    assert 100*10**4*(1+2*2*2+2*2) <= 10**8
    assert 3*10**8*10**12 <= 10**24
    # max(48, 2p) <= 24p for p >= 2.
    assert 24*10**20 < 10**22
    assert 2*10**24*10**7 < 10**32


def recursion():
    assert Q(1,2)+Q(1,8) < 1
    assert 4*Q(1,32) < (1-Q(1,2)-Q(1,8))**2
    assert (4*4*sum(2**k for k in range(6))) < 32**2
    assert 4*32 < 200
    assert 1024*PIHI < 57**2 and 58**4 < 10**8
    assert 20000*10**8*(200+10**32) < 10**50
    assert 3*50-2700 < -1
    assert 17**4 < 10**5 and 2*2*81*10**5 < 10**11
    assert 11+4*21-110 <= -15
    assert 2*(10**11)*(10**220+10**84) <= 10**240
    assert 2*21-22 >= 7
    assert 1+3*282+12+20 < 10**7
    assert 2*10**240*4**12 < 10**250
    L = 5*10**12
    assert L**2 >= 2*(3*10**12)**2 and (3*10**12)**2 >= 900*10**22
    assert Q(L**2,2*10**22)-Q(L**2,10**23) >= 1000 > 3*301
    K = PIHI**2/2*(3*L)**4+2*(9*PIHI*10**23)**2
    assert K < 3*10**53
    print(f"PASS covariance integral bound ~ {float(K):.9g}")


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    heat_and_boxes()
    normalized_rates()
    heat_transform_and_product()
    recursion()
    print("PASS scalar bounds for the heat averages, adjoint, moment and spectral tests")


if __name__ == "__main__":
    main()
