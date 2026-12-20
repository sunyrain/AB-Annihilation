"""Exact finite checks for Relative-Locality.tex using only the standard library."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def sign(z):
    return (z > 0) - (z < 0)


def heat_checks():
    """Only the polynomial bounds on the two radial factors are tested."""
    checked = 0
    for k in (Q(1), Q(4, 3), Q(2), Q(9), Q(100), Q(10**6)):
        alpha = 1 / (2 * k)
        a = 2*k+1
        cutoff = 2*a/alpha
        # exp(cutoff) >= cutoff^2/2 and exp(-1/16) >= 15/16.
        assert 1 / (a*cutoff**2) < alpha**2 * Q(15, 16)
        for i, j in product(range(17), range(33)):
            gamma = 1 + (k - 1) * i / 16
            z = cutoff * j / 16
            first = gamma * (z-2) - z + a
            second = gamma * (alpha**2*z-2*alpha) - alpha*z + a
            assert first >= 1 and second <= a-alpha*z/2
            if j >= 16:
                assert second <= 0
            else:
                assert second/(2*a) <= first
            checked += 1
    print(f"PASS  {checked} radial bounds through diffusivity ratio 10^6")


def four_reactions():
    checked = active = 0
    for a, b, u, v, c, d, w, z in product((0, 1, 3, 10), repeat=8):
        aa, bb = a+u+c+w, b+v+d+z
        ab = a*b+u*v+c*d+w*z
        excess = 2*ab-aa*bb
        x, y = (a-u)*(b-v), (c-w)*(d-z)
        assert x+y-excess == (a+u)*(d+z)+(c+w)*(b+v)
        assert max(excess, 0) <= max(x, 0)+max(y, 0)
        assert (sign(a-u)+sign(b-v))*(a*b-u*v) >= 2*max(x, 0)
        checked += 1
        active += excess > 0
    assert 0 < active < checked
    print(f"PASS  {checked} environments including {active} positive corrections")

def adjoint_identity():
    """Check the full untilted energy by two calculations on periodic cycles."""
    rng = Random(2601220)
    checked = 0
    for size, k in product((3, 4, 7, 11), (Q(1), Q(4, 3), Q(9), Q(1000))):

        def lap(row, i):
            return row[i-1] - 2*row[i] + row[(i+1) % size]

        for _ in range(32):
            c, e, m, x, y = [[] for _ in range(5)]
            for _ in range(size):
                a, b, u, v, d, f, w, z = (rng.randrange(12) for _ in range(8))
                h = Q(rng.randrange(10), 8)
                c0, e0 = Q(a+u+d+w, 4), Q(b+v+f+z, 4)
                prod = Q(a*b+u*v+d*f+w*z, 4)
                source = 2*max(prod-2*c0*e0, Q(0))
                c.append(c0+h)
                e.append(e0)
                m.append(prod-source/2)
                x.append(rng.randint(-12, 12))
                y.append(rng.randint(-12, 12))
                # Test the forcing and its size for the signed pair.
                A, B = a-d, f-b
                U, V = u-w, z-v
                actual = -a*b+d*f+u*v-w*z
                rem = actual - (-e0*(A-U)+(c0+h)*(B-V))
                shift = Q(abs(a+d-u-w)+abs(b+f-v-z), 4)+h
                assert shift <= c0+e0+h
                assert abs(rem) <= shift*(abs(A)+abs(B)+abs(U)+abs(V))
            g = [p-q for p, q in zip(x, y)]
            n = [p+q for p, q in zip(c, e)]
            flux = [k*p+q for p, q in zip(c, e)]
            lhs = rhs = Q(0)
            for i in range(size):
                xn, yn = lap(x, i), lap(y, i)
                nt = lap(flux, i)-2*m[i]
                gt = -k*xn+yn+n[i]*g[i]
                lhs -= nt*g[i]**2/2+n[i]*g[i]*gt
                rhs -= (flux[i]+flux[i-1])*(g[i]-g[i-1])**2/2
                rhs -= (n[i]**2-m[i])*g[i]**2
                rhs += (k-1)*g[i]*(e[i]*xn+c[i]*yn)
                net = n[i]**2-m[i]-(k-1)*e[i]**2/k
                assert net >= c[i]**2+e[i]**2/k >= n[i]**2/(k+1)
            assert isinstance(lhs, Q) and isinstance(rhs, Q) and lhs == rhs
            checked += 1
    print(f"PASS  {checked} periodic adjoint identities including the edge energy")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    heat_checks()
    four_reactions()
    adjoint_identity()
    print("Finite checks only. The switching and Gaussian estimates require review.")
