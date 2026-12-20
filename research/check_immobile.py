"""Finite rational checks for Immobile-Traps.tex.

A lazy, symmetric walk on a cycle tests the sign and stopping identities.
The discrete examples do not prove the continuous-time estimates, asymptotic
limits or infinite-volume assertions in the note.
"""
from fractions import Fraction as F
from itertools import product
from math import prod


def add(*vs):
    return tuple(sum(z) for z in zip(*vs))


def mul(c, v):
    return tuple(c*x for x in v)


def diff(v, w):
    return add(v, mul(-1, w))


def heat(v):
    return tuple((v[i-1] + 2*x + v[(i+1) % len(v)])*F(1, 4)
                 for i, x in enumerate(v))


def potential(v, t):
    h = mul(0, v)
    for _ in range(t):
        h = add(h, v)
        v = heat(v)
    return h, v


def scales():
    for d in (1, 2, 3):
        a = F(d, 4)
        k = 2-2*a
        assert k == 2-F(d, 2)
        assert 2-k-2*a == 0
        assert -16+d+6-k < 0
        assert max(0, 2-d)-k <= -F(1, 2)  # J / D before logarithms
        assert max(0, 2-d)-k+F(1, 8) < 0
        assert -30+8+max(0, 2-d) < 0
        if d == 1:
            assert k-F(d, 2) == 1
            continue
        r, l, j = (1, -16, 2) if d == 2 else (F(1, 8), 0, 5)
        powers = (d+d*(j-1)*r-2*k*j, d*(j-1)*(l+2)+10*j)
        assert powers == ((0, -8) if d == 2 else (F(-1, 2), 74))
        assert powers < (0, 0)
        assert (k*(r-1), F(1, 2)+k*l) < (0, 0)
        assert (2*r-2*k, 2*l+5) < (0, 0)
        assert a/(1-a) == (1 if d == 2 else 3)
    print("PASS 3 dimensions, current, interpolation, clusters and excess powers")


def quantiles():
    count = 0
    for raw in product((0, 1, 2, 8), repeat=4):
        vals = tuple(sorted(raw, reverse=True))
        for i in range(1, 32):
            q = F(i, 32)
            b = vals[(i-1)//8]
            m = sum(x*max(0, min(F(1, 4), q-F(j, 4)))
                    for j, x in enumerate(vals))
            excess = F(sum(max(0, x-b) for x in vals), 4)
            assert m == q*b+excess
            assert q*b <= m
            assert sum(x > b for x in vals) <= 4*q <= sum(x >= b for x in vals)
            assert m*m <= q*F(sum(x*x for x in vals), 4)
            count += 1
    print("PASS", count, "quantile cuts including split atoms")


def noisy_obstacle():
    """Discrete heat identity, reflected source and both sides of (21)."""
    n, horizon = 4, 5
    zero = (F(0),)*n
    delta = F(1, 8)
    steps = reflections = 0
    for xi in product((-2, 0, 3), repeat=n):
        h, g = potential(xi, 3)
        assert diff(heat(h), h) == diff(g, xi)
        for shift in range(n):
            for cap in (0, F(1, 2)):
                G = Z = zero
                K = {a: mul(-a, h) for a in (1+delta, 1-delta)}
                err = max(0, -min(h)*delta)
                for j in range(horizon):
                    M = tuple(F((i*i+shift+3*j) % 9-4, 7) for i in range(n))
                    obstacle = tuple(cap*((i+j+shift) % 2) for i in range(n))
                    trial = add(heat(G), xi, M)
                    G1 = tuple(map(max, trial, obstacle))
                    B = diff(G1, trial)
                    assert min(B) >= 0
                    assert all(b == 0 or u <= cap for b, u in zip(B, G1))
                    reflections += sum(b > 0 for b in B)
                    Z1 = add(heat(Z), M)
                    Y = diff(diff(G, Z), h)
                    Y1 = diff(diff(G1, Z1), h)
                    assert Y1 == add(heat(Y), g, B)
                    err = max(err, max(abs(z)-delta*y for z, y in zip(Z1, h)))
                    for a, values in K.items():
                        K[a] = tuple(map(max, mul(-a, h), add(heat(values), g)))
                    lo = add(h, Z1, K[1+delta])
                    hi = add(h, Z1, K[1-delta])
                    assert all(l-err <= u <= r+err+cap
                               for l, u, r in zip(lo, G1, hi))
                    steps += 1
                    G, Z = G1, Z1
    print("PASS", steps, "reflected steps and", reflections, "active source sites")


def optimum(field, t):
    vals = [(F(0),)*len(field)]
    for _ in range(t):
        vals.append(tuple(max(0, x) for x in add(field, heat(vals[-1]))))
    return vals


def follow(values, reward, stop):
    """Apply the given policy, interrupting on entering a marked site."""
    r = (F(0),)*len(stop)
    for row in values[1:]:
        trial = add(reward, heat(r))
        r = tuple(x if v > 0 and not hit else 0
                  for x, v, hit in zip(trial, row, stop))
    return r[0]


def marked():
    """Exhaust all iid backgrounds and Bernoulli marks on a cycle."""
    count = cases = 0
    for n, t in product((3, 4), (2, 4, 7)):
        zero = (0,)*n
        one = (1,)*n
        J = potential((1,)+(0,)*(n-1), t)[0][0]
        for p in (J/(8*t), J/(16*t)):
            mu = 3*p/(1-p)
            prob = (1+mu)/3  # background in {-1,2} of mean mu
            assert (1-p)*mu-3*p == 0
            EW = EC = EU = EB = ET = ER = EH = EP = F(0)
            for zeta in product((-1, 2), repeat=n):
                u = diff(zeta, mul(mu, one))
                W0 = optimum(u, t)
                WP = optimum(diff(u, mul(F(1, 5), one)), t)
                tau = follow(W0, one, zero)
                assert W0[t][0] <= WP[t][0]+F(tau, 5)
                assert follow(W0, zeta, zero) == W0[t][0]+mu*tau
                prob_z = prod(prob if x == 2 else 1-prob for x in zeta)
                for marks in product((0, 1), repeat=n):
                    prob_m = prod(p if b else 1-p for b in marks)
                    mass = prob_z*prob_m
                    xi = tuple(-3 if b else x for b, x in zip(marks, zeta))
                    clipped = tuple(max(-1, x) for x in xi)
                    val = optimum(xi, t)[t][0]
                    rew = follow(W0, xi, marks)
                    assert rew == follow(W0, zeta, marks)
                    assert val >= rew
                    survive = one
                    for _ in range(t):
                        survive = tuple(0 if b else x for b, x in
                                        zip(marks, heat(survive)))
                    EW += mass*val
                    EC += mass*optimum(clipped, t)[t][0]
                    EU += mass*W0[t][0]
                    EB += mass*optimum(zeta, t)[t][0]
                    ET += mass*tau
                    ER += mass*rew
                    EH += mass*(1-survive[0])
                    EP += mass
                    count += 1
            assert EP == 1
            assert EH <= 2*t*p/J <= F(1, 4)
            assert EW >= (1-EH)*t*mu >= F(3, 4)*t*3*p
            assert EW <= EC <= EB <= EW+t*mu
            assert EC-EW <= EH*EB
            assert EW >= ER >= EU+mu*ET-EH*EB
            cases += 1
    print("PASS", count, "marked walks over", cases, "exact laws, including (41)")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    scales()
    quantiles()
    noisy_obstacle()
    marked()
