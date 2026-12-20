"""Finite rational tests for Hitting-Capacity.tex, independent of the PDE.

The variable-depth flow test uses a branching activation law. Its events
have exactly the overlap required at each node. The analytic comparison
that gives overlap for the actual random field requires a separate proof.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod
from random import Random


def envelope():
    tests = 0
    for q in (4, 5, 6, 7, 9):
        k = q+3
        # Dyadic heights, irregular probability prefactors and their envelope.
        g = [F(1, 2**(q*n)*(1+(n % 3)*6)) for n in range(90)]
        assert all(a >= b for a, b in zip(g, g[1:]))
        T = [max(g[n-j]*F(1, 2**(k*j)) for j in range(n+1))
             for n in range(len(g))]
        for n, p in enumerate(T):
            assert g[n] <= p <= F(1, 2**(q*n))
            for m in range(n+1):
                assert T[n-m] <= 2**(k*m)*p
                assert p <= 13**2*T[n-m]*T[m]
                tests += 1
    print("PASS", tests, "dyadic height-envelope bounds")

    for u in range(-24, 25):
        for v in range(-24, 25):
            a, b = F(u, 7), F(v, 9)
            assert 2*(a+b/4)**2 <= 4*a*a+b*b/4
            # b represents the child contribution before rescaling back
            # by sqrt(2), so its squared unit weight is 2*b*b.
            assert F(5, 4)*(a+b)**2 <= 5*a*a+F(5, 6)*2*b*b
            assert (a*a-(a-b)**2)/2 == a*b-b*b/2
    print("PASS 2401 exponential-weight and Gaussian shift calculations")


def clusters():
    def formula(points, h2, radius):
        value = F(1)
        for i, (x, t) in enumerate(zip(points, h2)):
            d = min([radius]+[abs(x-y) for y in points[:i]])
            value *= min(t, radius)/max(d, min(t, radius))
        return value**2  # alpha=2, q=4

    rng = Random(20261220)
    cases = 0
    for m in range(2, 9):
        for _ in range(140):
            # Collinear points include coincident points and many cluster sizes.
            points = [F(0), F(1, 8)]+[F(rng.randrange(-16, 17), 2**rng.randrange(7, 20))
                                        for _ in range(m-2)]
            D = max(map(abs, points))
            h2 = sorted(F(1, 2**rng.randrange(1, 29)) for _ in points)
            h2[0] = min(h2[0], D)
            rho = D/8
            bad = 0
            while any(rho/8 <= abs(x-y) <= 4*rho
                      for x, y in combinations(points, 2)):
                rho /= 64
                bad += 1
            assert bad <= m*(m-1)//2
            groups = []
            for i, x in enumerate(points):
                for group in groups:
                    if abs(x-points[group[0]]) < rho/8:
                        group.append(i)
                        break
                else:
                    groups.append([i])
            assert len(groups) >= 2
            for group in groups:
                assert all(abs(points[i]-points[j]) < rho/8 for i, j in combinations(group, 2))
            local = prod(formula([points[i] for i in group], [h2[i] for i in group], rho)
                         for group in groups)
            original = formula(points, h2, F(1))
            ratio = rho**2*local/original
            assert (rho/D)**2 <= ratio <= (D/rho)**(2*(m-1))
            cases += 1
    print("PASS", cases, "cluster partitions, caps and joint-probability scaling")


def local_weights():
    # An abstract chain for (29)--(31). Each local weighted test is
    # bounded by the global mass and an arbitrarily discounted child sum.
    cases = 0
    for alpha in range(1, 6):
        eps = F(1, 8*2**(alpha+2))
        for depth in range(1, 64):
            bound = sum((8*eps*2**alpha)**j for j in range(depth+1))
            assert 1 <= bound <= F(4, 3)
            assert 1-8*eps*2**alpha*bound >= F(2, 3)
            cases += 1
    for bits in product(range(2), repeat=8):
        n = sum(bits)
        assert n*(n-1)//2 <= 4*max(n-1, 0)
    print("PASS", cases, "weighted tail recursions and 256 child overlap counts")


def flow_and_stopping():
    rng = Random(1341)
    corners = list(product(range(2), repeat=3))
    counts = [0, 0, 0, 0]

    class Node:
        def __init__(self, side, origin, depth, alpha):
            self.side = side
            self.origin = origin
            self.children = []
            if depth and (side == 1 or rng.randrange(10) > 2):
                for corner in rng.sample(corners, rng.randrange(1, 5)):
                    start = tuple(x+side*b/2 for x, b in zip(origin, corner))
                    self.children.append(Node(side/2, start, depth-1, alpha))
            # Conditional on a node being active, each child is independently
            # active with chance 2^(-alpha). An active leaf always hits.
            parent = side**alpha
            self.p = (parent*(1-prod(1-c.p/parent for c in self.children))
                      if self.children else parent)
            assert 0 < self.p <= parent

        def assign(self, mass, alpha, leaves):
            counts[0] += 1
            a = mass**2/self.p
            b = mass**2/self.side**alpha
            assert b <= a
            if not self.children:
                counts[1] += 1
                # Shared face and corner representatives are allowed.
                point = tuple(y+self.side*t for y, t in zip(self.origin, rng.choice(corners)))
                leaves.append((point, self.side, mass))
                return b
            p = [child.p for child in self.children]
            s = sum(p)
            pairs = sum(u*v for u, v in combinations(p, 2))/self.side**alpha
            assert pairs <= 4*(s-self.p)
            weights = [v/s for v in p]
            t = sum(w*w for w in weights)
            next_a = sum((w*mass)**2/v for w, v in zip(weights, p))
            next_b = sum((w*mass)**2/(self.side/2)**alpha for w in weights)
            assert a-next_a >= b*(1-t)/8
            assert b*(1-t) == b-F(1, 2**alpha)*next_b
            return b+sum(c.assign(mass*w, alpha, leaves)
                         for c, w in zip(self.children, weights))

    for alpha in (1, 2, 3, 4):
        for _ in range(8):
            root = Node(F(1), (F(0),)*3, 4, alpha)
            leaves = []
            total_b = root.assign(F(1), alpha, leaves)
            assert (1-F(1, 2**alpha))*total_b <= 9/root.p
            assert sum(v for _, _, v in leaves) == 1
            energy = F(0)
            for x, rx, vx in leaves:
                for y, ry, vy in leaves:
                    d = max(abs(u-v) for u, v in zip(x, y))
                    # Sup distance dominates the Euclidean kernel from above.
                    radius = max(rx, ry, d)
                    energy += vx*vy/radius**alpha
                    counts[2] += 1
                    counts[3] += rx != ry
            assert energy <= 125*2**alpha*total_b
    assert counts[3] > 0
    print("PASS", counts[0], "flow nodes,", counts[1], "terminal cubes,",
          counts[2], "kernel pairs including", counts[3], "unequal stopping depths")


def occupation():
    # A periodic line with a translation-invariant pair kernel. Test the
    # reverse-order integrations at equal heights, allowing repeated points.
    n = 5
    cases = 0
    for alpha in (1, 2, 3, 4):
        for h2 in (F(1, 8), F(1, 3), F(1)):
            def kernel(x, y):
                distance = min(abs(x-y), n-abs(x-y))
                return max(h2, F(distance, n))**(-alpha)

            integral = sum(kernel(0, x) for x in range(n))/n
            for m in range(1, 5):
                total = F(0)
                for points in product(range(n), repeat=m):
                    total += prod(max(kernel(x, y) for y in points[:i])
                                  for i, x in enumerate(points) if i)
                    cases += 1
                assert integral**(m-1) <= total/n**m <= factorial(m-1)*integral**(m-1)
    for depth in range(80):
        for alpha in (1, 2, 3, 4, 5):
            cost = sum(F(2)**((alpha-3)*j) for j in range(depth+1))
            leading = (depth+1 if alpha == 3 else F(2)**(max(0, alpha-3)*depth))
            assert leading <= cost <= 2*leading
    print("PASS", cases, "joint occupancy tuples and 400 dimensional shell sums")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    envelope()
    clusters()
    local_weights()
    flow_and_stopping()
    occupation()
