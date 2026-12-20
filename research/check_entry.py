"""Scalar checks for Stationary-Entrance.tex, 20 December 2026.

These tests use no random simulation. They do not prove the transition,
compactness, stochastic or PDE assertions in that note.
"""

from fractions import Fraction as Q
from itertools import product
import sympy as S


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def signed_flow():
    a, b, A, B, z = S.symbols("a b A B z", real=True)
    v = S.Matrix([a-A, -(b-B)])
    J = S.Matrix([[-b-B, a+A], [b+B, -a-A]])/2
    assert (J*v - S.Matrix([-a*b+A*B, a*b-A*B])).expand() == S.zeros(2, 1)
    assert S.ones(1, 2)*J == S.zeros(1, 2)
    seed = [1+(S.sqrt(1+z*z)+sign*z)/2 for sign in (1, -1)]
    assert S.simplify(seed[0]-seed[1]-z) == 0
    derivatives = [S.diff(f, z) for f in seed]
    assert S.simplify(derivatives[0]-derivatives[1]-1) == 0
    assert S.simplify(-derivatives[0]*derivatives[1]-1/(4*(1+z*z))) == 0
    print("PASS signed difference matrix, seed charge and positive split")


def scaling():
    d, t, u, x, lam = S.symbols("d t u x lam", positive=True)
    # Point amplitude, noise direction and integrated volume in (3.1).
    scale = d**(-1)*d*d**(S.Integer(4)/2)*d**(-S.Integer(4)/2)
    assert S.simplify(scale) == 1
    k = lambda v, y: S.exp(-y*y/(4*v))/(4*S.pi*v)**2
    assert S.simplify(k(t, x/S.sqrt(d))/d**2-k(d*t, x)) == 0
    # Mean m at u=1 under comparison m'=-m^2, then rescaled by lam.
    m = S.symbols("m", positive=True)
    mean = m/(1+(u-1)*m)
    assert S.cancel(S.diff(mean, u)+mean**2) == 0
    assert S.cancel(lam*mean.subs(u, lam)-1 - (m-1)/(1+(lam-1)*m)) == 0
    for j in range(20):
        q = lam**(-j)
        durations = sum((lam-1)*q*lam**l for l in range(j))
        assert S.cancel(q+durations) == 1
    print("PASS heat scaling, physical-time seed, Riccati comparison, 20 meshes")


def upper():
    count = 0
    for i in range(1, 33):
        lam = 1+Q(i, 64)
        d = (lam-1)/2
        for j in range(65):
            C = Q(j, 16)
            M = 6*C+72/d
            assert 2*M/lam-M >= M/3
            assert M/3-C >= M/6
            assert d*(M/3-C)**2 > M
            N = 5*C+144
            assert 2*Q(19, 20)*N-Q(3, 2)*N == Q(2, 5)*N
            assert N*Q(2, 5)-C >= N/5
            assert Q(1, 4)*(N*Q(2, 5)-C)**2 > Q(4, 3)*N
            count += 1
    print(f"PASS {count} rational pairs in both mean inductions")


def coupling():
    # Exact recursion after averaging all cyclic rotations of a bad
    # interval pattern. Within each pattern the bad events are dependent.
    count = 0
    for n in range(1, 9):
        for pattern in product((0, 1), repeat=n):
            eta = Q(sum(pattern), n)
            k = Q(2, 7)
            q = 1-k
            errors = [1]*n
            for step in range(n):
                errors = [q*errors[j]+k*(eta+pattern[(j+step) % n])
                          for j in range(n)]
            assert sum(errors)/n == q**n+2*eta*(1-q**n)
            assert sum(errors)/n <= q**n+2*eta
            count += 1
    print(f"PASS {count} dependent bad-interval patterns for (9)")


def hermite():
    # For a product of normalized Hermite polynomials indexed by i,j,k
    # with total degree n both sides of (18) reduce to the terms below.
    r = S.symbols("r", positive=True)
    count = 0
    for n in range(1, 33):
        assert S.integrate(n*r**(n-1), (r, 0, 1)) == 1
        for i in range(n+1):
            for j in range(n-i+1):
                k = n-i-j
                assert (i+j+k)*r**(n-1) == S.diff(r**n, r)
                count += 1
    assert 2*Q(3, 4)-1 == Q(1, 2)
    print(f"PASS {count} Hermite multi-indices in the covariance identity")


if __name__ == "__main__":
    signed_flow()
    scaling()
    upper()
    coupling()
    hermite()
