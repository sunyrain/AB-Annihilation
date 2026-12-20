"""Finite scalar and tree checks for Critical-Geometry.tex.

Rational implications and 192-bit Arb enclosures do not prove the analytic
or random-field arguments. The finite trees need no dimension assumption.
"""
from fractions import Fraction as F
from flint import arb, ctx

ctx.prec = 192


def exponents():
    assert 4*3-3*F(7, 2) == F(3, 2)  # Jensen on a cube
    assert F(7, 2)-3 == F(1, 2)
    assert (1-F(1, 4))*F(1, 2) == F(3, 8)
    assert 1-F(1, 4)-2*F(1, 16) > F(1, 2)
    assert F(3, 4)*F(1, 4) == F(3, 16)  # d E[F] / dt coefficient
    assert F(3, 16)/3 == F(1, 16)
    for m in range(1, 31):
        for i in range(1, 11):
            theta = F(i, 20)
            gap = theta/(4*m)
            assert 0 < gap <= F(1, 8)
            assert gap < theta/(3*m)
            assert F(3, 2)+gap == (3+2*gap)/2
            assert gap/2-gap < 0
    print("PASS heat, derivative, loss and negative-moment powers")


def tree():
    # Prefix masses include all descendants, even those outside the low set.
    depth, theta = 12, F(1, 8)
    begin = 3
    count = good_counts = 0
    for seed in range(8):
        full = [None]*(depth+1)
        full[depth] = [1+((x*31+seed*11) ^ (x >> 4)) % 4 for x in range(2**depth)]
        for n in range(depth-1, -1, -1):
            full[n] = [a+b for a, b in zip(full[n+1][::2], full[n+1][1::2])]
        root = full[0][0]
        for mask in (0b010101010101, 0b101010101010, 0b000111000111,
                     0b011001101100, 0b111111111111, 0b000000000100):
            active = [set() for _ in full]
            active[depth] = {x for x in range(2**depth)
                             if (x & mask) == ((seed*151) & mask)}
            for n in range(depth-1, -1, -1):
                active[n] = {x >> 1 for x in active[n+1]}
            for m in (1, 2):
                good = set()
                for n in range(begin, depth-m+1):
                    for x in active[n]:
                        mass = sum(full[n+m][y]
                                   for y in range(x << m, (x+1) << m)
                                   if y in active[n+m])
                        if mass <= (1-theta)*full[n][x]:
                            good.add((n, x))
                smallest = depth
                weighted = [F(0)]*m
                for leaf in active[depth]:
                    by_residue = [0]*m
                    for n in range(begin, depth-m+1):
                        if (n, leaf >> (depth-n)) in good:
                            by_residue[n % m] += 1
                    smallest = min(smallest, sum(by_residue))
                    for j, visits in enumerate(by_residue):
                        weighted[j] += full[depth][leaf]*(1-theta)**(-visits)
                assert all(x <= root for x in weighted)
                if smallest >= depth//3:
                    good_counts += 1
                    mass = sum(full[depth][leaf] for leaf in active[depth])
                    assert mass <= m*(1-theta)**(depth//(3*m))*root
                count += 1
    assert 0 < good_counts < count
    print("PASS", count, "weighted trees and", good_counts, "frequency bounds")


def scalar_minimum():
    count = 0
    for n in range(1, 52):
        y = F(n, 11)
        for j in range(47):
            z = F(j, 13)
            ad = z**4/12
            lhs = (y+4*ad/y**3-F(4, 3)*z)*3*y**3
            rhs = (y-z)**2*(3*y*y+2*y*z+z*z)
            assert lhs == rhs >= 0
            count += 1
    assert F(4, 3)**4*12 == F(1024, 27)
    assert 9/F(1024, 27) == F(243, 1024)
    print("PASS", count, "scaled Jensen minima and the dimension threshold")


def covariance():
    alpha = arb(3)/4
    C = 16*alpha.gamma()**2/(2*alpha).gamma()/(4*arb.pi())**(arb(3)/2)
    # Integrate the time domain covariance over positive log scales using
    # the binomial series for sqrt(1+s), then double. Consecutive partial
    # sums enclose the alternating remainder.
    coefficient = arb(1)
    total = arb(0)
    for n in range(1, 1026):
        coefficient *= (arb(3)/2-n)/n
        total += coefficient/(n-arb(1)/4)
        if n == 1024:
            upper = 8*(4-total)/(4*arb.pi())**(arb(3)/2)
    lower = 8*(4-total)/(4*arb.pi())**(arb(3)/2)
    assert lower < C < upper
    assert upper-lower < arb("1e-8")
    threshold = 243*C**2/1024
    assert arb("0.08") < threshold < arb("0.1")
    print("PASS integrated covariance", C)
    print("PASS sufficient normalized intensity", threshold)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    exponents()
    tree()
    scalar_minimum()
    covariance()
