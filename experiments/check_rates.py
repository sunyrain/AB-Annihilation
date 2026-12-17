"""Independent two-site survival benchmark for both reaction conventions."""
import csv
import numpy as np
from scipy.linalg import expm
from numba import njit
from annihilation import HERE, simulate


@njit
def sample(rate, n, seed):
    total = 0
    alive = np.zeros(3, np.int64)
    for j in range(n):
        a,b,m = simulate(seed+j, 1, 2, 2, 1.5, .5, 1, rate)
        if a == b == 1:
            total += 1
            alive += m[:,0]
    return total, alive


if __name__ == "__main__":
    with (HERE/"two_sites.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["reaction", "time", "boxes_AB", "survivors", "empirical", "exact", "z_score"])
        for rate, seed in [(0., 421100), (4., 641100)]:
            n, alive = sample(rate, 200000, seed)
            # Each of the two directions takes a walker to the other site.
            # The transient states are separate and together, starting separate.
            move = 2*(1.5+.5)
            Q = np.array([[-move, move], [move, -move-rate]])
            for t, k in zip([1, 2, 4], alive):
                p = np.exp(-move*t) if rate == 0 else expm(t*Q)[0].sum()
                err = (k-n*p)/np.sqrt(n*p*(1-p))
                print(rate, t, n, k, p, err)
                w.writerow([rate or "instant", t, n, k, k/n, p, err])
                assert abs(err) < 5
