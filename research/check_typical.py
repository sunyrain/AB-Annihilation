"""Finite checks for Typical-Entrance.tex. No particle simulation is used."""
from fractions import Fraction as Q
from itertools import product
import sympy as S

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def normalization():
    k, d, v, t, q, x, y, r = S.symbols("k d v t q x y r", positive=True)
    R2 = d*t
    w = k*t/R2**2
    assert S.cancel(w - k/(d**2*t)) == 0
    assert S.cancel(w.subs(t, t*q)-w/q) == 0
    assert S.cancel(k*(k*x*y)-(k*x)*(k*y)) == 0
    tau = k*S.sqrt(v)/d
    kappa = tau**2/(16*S.pi**2)
    vc = 32*S.pi**2*(d/k)**2
    assert S.cancel(kappa-2*v/vc) == 0
    assert S.cancel((1+kappa/2)/k - (1/k+k*v/(32*S.pi**2*d**2))) == 0
    # Positive comparison and correction for a variable integrated profile.
    m = 1+kappa/2
    assert S.expand(r+x-y-v-x-((m*r-y)-kappa*r/2-v)) == 0
    assert S.expand((x-y-v)-(m-y)-(x-m-v)) == 0
    print("PASS particle scaling, product, strength, dimension and drift")


def drift():
    count = 0
    for period in range(1, 8):
        for seq in product((-1, 0, 1), repeat=period):
            if sum(seq) != 0:
                continue
            # Deterministic finite cycles of mean zero, with returns.
            for offset in range(period):
                steps = seq[offset:]+seq[:offset]
                D = [0]
                for d in steps+steps:
                    D.append(D[-1]+d)
                assert D[period] == D[2*period] == 0
                for n in range(1, period+1):
                    assert D[period+n] == D[n]
                    upper = max(D[i]-min(D[:i+1]) for i in range(n+1))
                    assert max(abs(x) for x in D[:n+1]) <= abs(D[n])+upper
                    assert all(D[n]-D[i] == sum(steps[i:n])
                               for i in range(n+1))
                    count += 1
    print("PASS", count, "shifted subintervals of zero-drift finite cycles")


def residual():
    count = 0
    for u, a, c, m, f in product(range(7), range(6), range(5),
                                 range(5), range(9)):
        if a <= c or c*m > u:
            continue
        h = max(Q(0), u*Q(f, 8)-a*m)
        assert h+c*m <= u
        for weight in (Q(3, 5), Q(1), Q(8, 7)):
            assert weight*c*m+weight*h <= weight*u
            count += 1
    print("PASS", count, "shifted positive comparisons including c=0")


def exponents():
    count = 0
    for n in range(1, 12):
        for a in range(1, 2**n):
            k = Q(2*a, 2**n)
            q = 4/(2-k)
            P = q*q
            gamma = (1/q-1/P)/(1-1/P)
            gap = gamma-k/(2*(q-1))
            assert gap == (2-k)/(2*(q*q-1))
            eta = gap/(2*(1-gamma))
            assert (1+eta)*(1-gamma)+k/(2*(q-1)) == 1-gap/2 < 1
            count += 1
    print("PASS", count, "integrability gaps with subpower growth")


def rates():
    count = 0
    for m, u, g in product(range(1, 18), range(23), range(23)):
        if g < u:
            continue
        assert abs(u-m) <= abs(g-m)+g-u <= 2*abs(g-m)+m-u
        count += 1
    print("PASS", count, "absolute rate bounds")
    count = 0
    for n, h in product(range(1, 33), range(1, 13)):
        for k in range(-n+1, 1):
            weight = sum(1 for i in range(-n-h+1, 1) if 0 <= k-i < h)
            assert weight == h
            count += 1
    print("PASS", count, "full weights on the enlarged time windows")


if __name__ == "__main__":
    normalization()
    drift()
    residual()
    exponents()
    rates()
