"""Exact bounds for the heat-weighted test in Critical-Bands.tex.

These scalar checks do not establish the analytic and probabilistic estimates.
"""
from fractions import Fraction as F
from math import factorial


def require(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def exp_upper(x, order):
    # Taylor at zero for exp(-x), even order. The next derivative is negative.
    require(x >= 0 and order % 2 == 0, "upper Taylor bound")
    return sum((-x)**j / factorial(j) for j in range(order + 1))


def early_upper(p, cut):
    # Integral of x^2 (p-2x) times the fourth Taylor polynomial.
    return sum((-2*(1-cut))**j / factorial(j) * p*(p/2)**(j+3) / ((j+3)*(j+4))
               for j in range(5))


def moving_denominator():
    p, q, eps = F(31, 30), F(1, 8), F(1, 8)
    theta = F(9, 20)
    cut = F(15, 17)**30
    eta, z = F(1, 30_000), 2_000
    c = (F(17, 15)-1)/(p-1)
    require(max(p+2*q, 1+q/(2*eps)) <= F(3, 2), "deficit threshold")
    require(c == 4 and (p-1+exp_upper(p, 8))*c/(4*(1-eps)) < theta < F(1, 2),
            "recent term with reduced diffusivity")
    cap = F(24, 1000)
    require(cut < cap and early_upper(p, cap) < F(7, 1000), "early term")
    dyadic = F(22, 1000)
    require((1-dyadic)**30 > F(1, 2), "lower bound on 1 - 2^(-1/30)")
    first = 4*eta/(q*dyadic)
    second = z*cap**2*F(7, 1000)/(16*(p-1)*(1-2*theta))
    total = (4+1/(2*(1-eps)))*(first+second+2*eta/q)
    require(total == F(44048, 48125) < 1, "moving denominator contraction")
    print(f"PASS  density test at eta={eta}, z_R={z}, contraction at most {total}")

    # Dimensionless x_i=k t a_i, y_i=k t b_i. Test the remaining integrand
    # before dropping the nonnegative square in the diffusion terms.
    table = (0, F(1, 16), F(1, 2), 1, F(3, 2), 2, 8)
    count = 0
    for x1 in table:
        for x2 in table:
            for y1 in table:
                for y2 in table:
                    g = F(x1+x2)/2+q
                    ell = min(x1+y1, x2+y2)
                    m = F(x1*y1+x2*y2)/2
                    cost = p + (q+4*q*q+m)/g - g + 2*q - y1-y2
                    require(cost <= 2*max(0, F(3, 2)-ell), "pointwise reaction")
                    count += 1
    print(f"PASS  {count} direct rational reaction samples, including zeros")
    print("The hypotheses on the density deficit and locality are separate inputs.")


def exp_lower(x, n=140):
    require(x >= 0, "positive exponential argument")
    return sum(x**j / factorial(j) for j in range(n+1))


def quantitative():
    # All numerical steps below use rational bounds.  For exp(x) with
    # 0 <= x < 1 we may also use exp(x) <= 1/(1-x).
    sigma, u = 10_000, F(64, 3)
    require(3*9*(16+8+4+2) <= 30**2, "strip size")
    require(105 * 200**4 < 40**8, "eighth Gaussian moment in (8)")
    require(2*30**2*20**2 < 1000**2, "source coefficient")
    require(F(2, 48)+F(32**2, 48**2) >= F(1, 20), "source envelope")
    require(96*4*2 < exp_lower(3*u), "resampling recursion")
    envelope = 2*(900+1000*sigma)
    bound = 64*32**4 + 16*48**2*6*envelope*(u**2+3*u+3)/exp_lower(u)
    require(bound < 72_000_000, "spectral density")
    require(36_000_000*5 <= 300_000_000, "unshifted bound")
    print("PASS  weighted covariance <= 72000000 pi^2 B_2^2 for sigma_s <= 10000")

    s, j = F(1, 2**56), 64
    require(2*200**2 < 300**2 and 45**4 < 162**3, "strip smoothing")
    require(exp_lower(F(j*j,48)) > 10**36, "tail at 64")
    jf = envelope*(1+F(j*j,48))/10**36
    coeff = 300/s*(36*j**3*s*F(1,2**28)/45 + jf)
    require(coeff < F(1,2) and 4*j*j*s < 1, "fourth moment absorption")
    require(600*4/s < 10**21 and 2*(4*F(8,7))**2 < 100, "ball fourth moment")
    print("PASS  M_4 <= 10^22 M_2 under the kernel and Gaussian inputs")

    small, bias, eps = F(1, 10**6), F(1, 10**4), F(6, 10**5)
    require(200 < 15**2 and 15*small/eps == F(1,4), "Gaussian event")
    gap = F(6,1000)
    start = F(65,100)
    meanplus = F(22,100000)
    require(4*small**2/start + 2*bias < meanplus, "mean upper error")
    require(1/start + meanplus < F(155,100), "means")
    require(2*F(155,100)*meanplus*(1-start) < F(3,10000), "mean loss")
    dmax = F(14,10)
    require(16/(8-dmax)/(1-1/(4*(8-dmax))) < 3, "kernel L2 ratio")
    require(16/(1-1/(4*(4-dmax))) < 18, "kernel peak ratio")
    require((15*eps)**2 < F(15,100)*(F(26,10000)-2*bias)**2, "initial cost")
    linear = F(155,100)*3*eps
    slack = F(64-3,10000) - 9*eps**2/gap**2
    require(slack > 0 and linear**2*2 < gap*slack**2, "early loss")
    require(F(16)/(F(6,100)*F(15,2)) < 36 and F(8,7)+meanplus < F(117,100),
            "last-interval envelope")
    require(F(117,100)+36*7*eps < F(5,4), "short-time upper bound")
    d = F(16,100)
    require(1/(1-4*d/15)**2/(1-1/(15-4*d)) < F(6,5), "heat average")
    require(gap*(F(5,4)**2*F(6,5)-1) < F(53,10000), "last loss")
    require(F(26+64+53,10000) < F(2,100), "species lower bound")

    p, q, d, alpha, theta = F(161,160), F(1,1000), F(998,1000), F(98,100), F(933,1000)
    r = 1/(2*(1-d))
    require(r == 250 and p+2*q+1+r*q < 3, "exceptional residual")
    require(p+2*q+(1+r*q)*q/alpha < alpha+2*(1-alpha)*alpha, "ordinary residual")
    eta, dyad = F(1, 10**14), F(4,1000)
    require(2*(10**44*F(1,4)**100)**2 < eta**2, "exceptional set")
    require((1-dyad)**160 > F(1,2), "dyadic factor")
    require(10*(p-1+exp_upper(p,8))/(4*d) < theta < alpha, "recent absorption")
    require(72_000_000/d**3 < 75_000_000, "shifted spectral coefficient")
    cap = F(613,10**7)
    require(F(16,17)**160 < cap and early_upper(p,cap) < F(6,1000), "early integral")
    cost = 75_000_000*cap**2*F(6,1000)/(16*(p-1)*(1-theta/alpha))
    total = (2/alpha+1/(2*d))*(3000*eta+6000*eta/dyad+cost)
    require(0 < total < F(9,10), "explicit contraction")
    print("PASS  two-sided mean and one-sided field constants at sigma_s <= 1e-6")
    print(f"PASS  contraction at most {total} < 0.90 for d_f/d_s <= 2")
    print("Scalar checks only. The common-noise, kernel and analytic estimates require review.")


def main():
    p = F(161, 160)
    r = F(16, 17)
    cut = r**160
    c = (1/r - 1)/(p - 1)
    theta = F(93, 100)
    cap = F(613, 10**7)
    require(c == 10 and 0 < cut < cap < 1, "time split")
    require((p-1 + exp_upper(p, 8))*c/4 < theta < 1, "recent interval")
    # The exponential increases as the cut moves right, so use the larger cut.
    integral = early_upper(p, cap)
    require(0 < integral < F(6, 1000), "early integral")
    # Independent polynomial integration in the normalized variable y=2x/p.
    check = sum((-(1-cap)*p)**j / factorial(j) * (F(1, j+3) - F(1, j+4))
                for j in range(5)) * p**4/8
    require(integral == check, "monomial integration")
    b, z = F(1, 5000), 300_000_000
    slack = p-1 - b - z*cap**2*F(6, 1000)/(16*(1-theta))
    require(slack > F(1, 100000), "strict contraction")
    print("PASS  heat-weighted split: p=161/160, theta=93/100, C=10")
    print("PASS  lambda < 613/10^7, early integral < 0.006")
    print(f"PASS  z <= {z}, b <= {b}, conservative slack {slack}")
    print("Requires delta <= d_s, alpha=1, the relative band bound and (R).")
    moving_denominator()
    quantitative()


if __name__ == "__main__":
    main()
