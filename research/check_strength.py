"""Finite checks of the scalar implications in Large-Strength.tex."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def sgn(x):
    return int(x > 0)-int(x < 0)


def check_identical():
    cases = overlaps = projections = 0
    for a, b, u, v in product(range(11), repeat=4):
        A, B = a-u, b-v
        X, P = abs(A)+abs(B), A-B
        Z = min(abs(A), abs(B)) if A*B > 0 else 0
        assert X == abs(P)+2*Z
        c, e = Q(a+u, 2), Q(b+v, 2)
        loss = (sgn(A)+sgn(B))*(a*b-u*v)
        assert loss >= 2*(c+e)*Z
        assert a*b-u*v == e*A+c*B
        for k in (1, Q(3, 2), Q(5, 2), 10, 1000):
            f = k*A-B
            l, h = sorted((P, k*P))
            assert abs(f-max(l, min(f, h))) == (k-1)*Z
            projections += 1
        overlaps += int(A*B > 0)
        cases += 1
    print(f"PASS {cases} paired reactions, {overlaps} overlaps, {projections} projections")


def check_kato():
    random = Random(133731)
    # Use the four-dimensional nearest-neighbour Laplacian, with zeros at
    # the center included deliberately to check the symmetric sign convention.
    for i in range(10000):
        A = [random.randrange(-6, 7) for _ in range(9)]
        B = [random.randrange(-6, 7) for _ in range(9)]
        if i % 9 == 0:
            A[0] = 0
        c = abs(A[0])+random.randrange(8)
        e = abs(B[0])+random.randrange(8)
        k, sigma = random.randrange(1, 1000), random.randrange(1, 1000)
        source = sigma*(e*A[0]+c*B[0])

        def lap(x):
            return sum(x[1:])-8*x[0]

        lhs = sgn(A[0])*(k*lap(A)-source)+sgn(B[0])*(lap(B)-source)
        z = min(abs(A[0]), abs(B[0])) if A[0]*B[0] > 0 else 0
        rhs = lap([k*abs(x)+abs(y) for x, y in zip(A, B)])-2*sigma*(c+e)*z
        assert lhs <= rhs
    print("PASS 10000 four-dimensional discrete Kato inequalities")


def check_secants():
    def sec(a, b):
        return Q(abs(a)-abs(b), a-b) if a != b else Q(sgn(a))

    comparisons = 0
    for a, b, x, y in product(range(-6, 7), repeat=4):
        gamma, fresh = sec(a, b), sec(x, y)
        assert -1 <= gamma <= 1 and gamma*(a-b) == abs(a)-abs(b)
        for cutoff in (Q(1, 2), 1, 3, 5):
            cost = 2*((abs(a) <= cutoff)+(abs(b) <= cutoff))
            assert abs(gamma-fresh) <= cost+Q(4*(abs(a-x)+abs(b-y)))/cutoff
            comparisons += 1
    for p, eta, alpha in product((2, 4, 10, 96, 10000),
                                 (Q(1, 7), Q(1, 48), Q(1, 10**6)),
                                 (Q(1, 2), Q(1, 10**6), Q(1, 10**15))):
        gain = min(Q(1, 8), eta, alpha*eta/8)/p
        assert gain <= alpha/(4*max(2*p, 1/eta))
        assert gain <= eta/2
        assert (Q(1, 2)+gain)*(1-gain) >= Q(1, 2)
    print(f"PASS {comparisons} secant comparisons and 45 exponent choices")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable Python assertions.")
    check_identical()
    check_kato()
    check_secants()
