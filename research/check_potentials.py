"""Independent finite checks for Localized-Potentials.tex. Standard library."""
from fractions import Fraction as Q
from itertools import product
import random


def scale_tests():
    # Check rational inequalities well beyond the range of the earlier contraction.
    contrasts = sorted({Q(i, j) for j in range(1, 21) for i in range(j, j + 65)}
                       | {Q(10**i) for i in range(1, 21)})
    hits = 0
    for k in contrasts:
        gamma, kappa = 1/(4*k), 1/(100*k)
        power = 2*k + 1
        beta = gamma/(4*power)
        assert 0 < beta < Q(1, 4)
        assert 2*power*beta < gamma
        assert kappa + (2*kappa - Q(1, 2))*2/k <= -Q(95, 100)/k < -gamma
        assert 2 - (5400*k)*kappa < -50
        assert 4-2*40 < -40*Q(5, 4)
        for d in (1, (k+1)/2, k):
            for z in (0, Q(1, 2), 1, 2, 10, k*k):
                # Apply -p f - z f' - d (2 f' + z f'') to f = exp(-z/K).
                upper = -2/k + z/k - d*(-2/k + z/k**2)
                assert upper == 2*(d-1)/k + (1-d/k)*z/k >= 0
                alpha = 1/(2*k)
                assert power-2*d+(d-1)*z >= 1
                assert (power-2*alpha*d-alpha*(1-alpha*d)*z
                        <= power-alpha*z/2)
                hits += 1
    print(f"PASS {len(contrasts)} scale and {hits} Gaussian barrier tests")


def product_tests():
    count = 0
    for k, p, f in product((Q(1), Q(3, 2), Q(8, 3), Q(10), Q(10**6)),
                           range(-20, 21), range(-41, 42)):
        lo, hi = sorted((p, k*p))
        nearest = max(lo, min(hi, f))
        err = abs(f-nearest)
        value = (f-p)*(f-k*p)
        assert (err == 0) == (value <= 0)
        assert value == f*f+k*p*p-(k+1)*p*f
        assert value <= (k-1)*abs(p)*err + err**2
        count += 1
    print(f"PASS {count} scalar interval projections and dissipations")


def product_identity():
    # Check (17) with space-dependent tests on a periodic grid, with
    # time-midpoint differentiation and summation by parts on directed edges.
    rng = random.Random(20261220)
    count = 0
    for side in (3, 4, 5):
        size = side**4
        edges = []
        for i in range(size):
            for a in (1, side, side**2, side**3):
                j = i+a if i//a % side < side-1 else i-a*(side-1)
                edges.append((i, j))
        for _ in range(24):
            v, w = [[rng.randrange(-50, 51) for _ in range(size)] for _ in range(2)]
            chi = [rng.randrange(10) for _ in range(size)]
            # Use v+w instead of their average, so both sides are doubled.
            total = [x+y for x, y in zip(v, w)]
            speed = [y-x for x, y in zip(v, w)]
            lap = [0]*size
            change = correction = 0
            for i, j in edges:
                grad = total[j]-total[i]
                lap[i] += grad
                lap[j] -= grad
                change += chi[i]*((w[j]-w[i])**2-(v[j]-v[i])**2)
                correction += speed[j]*(chi[j]-chi[i])*grad
            lhs = sum(c*l*f for c, l, f in zip(chi, lap, speed))
            assert lhs == -change-correction
            count += 1
    print(f"PASS {count} weighted discrete product identities in dimension four")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable Python assertions.")
    scale_tests()
    product_tests()
    product_identity()
