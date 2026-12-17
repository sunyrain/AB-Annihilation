"""Continuous-time random walks on periodic lattices, with exact pair reactions."""
from pathlib import Path
import csv
import argparse
import time
from concurrent.futures import ThreadPoolExecutor

from numba import njit
import numpy as np

HERE = Path(__file__).resolve().parent


@njit(inline="always")
def push(state, count, site):
    head, after, before, pos = state
    prev = head[site]
    if prev >= 0:
        before[prev] = count
    after[count] = prev
    before[count] = -1
    pos[count] = site
    head[site] = count
    return count + 1


@njit(inline="always")
def pop(state, count, site):
    # Particles at one site are exchangeable. Remove its list head, then
    # compact the dense sampling array by moving the final particle.
    head, after, before, pos = state
    i = head[site]
    assert i >= 0
    j = after[i]
    head[site] = j
    if j >= 0:
        before[j] = -1
    last = count-1
    if i != last:
        s = pos[last]
        b, a = before[last], after[last]
        if b < 0:
            head[s] = i
        else:
            after[b] = i
        if a >= 0:
            before[a] = i
        pos[i], before[i], after[i] = s, b, a
    return last


@njit
def state_space(nsites, particles):
    return (np.full(nsites, -1, np.int32), np.empty(particles, np.int32),
            np.empty(particles, np.int32), np.empty(particles, np.int32))


@njit(nogil=True)
def simulate(seed, d, L, end, DA, DB, cluster, rate, audit=False):
    """One independent box. rate=0 denotes immediate annihilation."""
    np.random.seed(seed)
    sites = L**d
    # Each site holds +k or -k with probability 1/(2k) each, otherwise 0.
    # E[A] = E[B] = 1/2. Var(A-B) = k. Do not impose global neutrality.
    x = np.random.randint(0, 2*cluster, sites)
    aa, bb = np.sum(x == 0)*cluster, np.sum(x == 1)*cluster
    a, b = state_space(sites, aa), state_space(sites, bb)
    occ = np.zeros(sites, np.int32)
    na = nb = 0
    for i in range(sites):
        if x[i] == 0:
            for _ in range(cluster):
                na = push(a, na, i)
        elif x[i] == 1:
            for _ in range(cluster):
                nb = push(b, nb, i)
            occ[i] = cluster
    assert na == aa and nb == bb
    axis = np.array([1,L,L*L],dtype=np.int64)
    t = 0.
    out = np.empty((end+1,2), np.int64)
    h = 0
    bound = cluster
    while h <= end:
        ra, rb = na*DA*2*d, nb*DB*2*d
        # A clock of rate lambda * bound per A, accepted with n_B/bound,
        # has exactly the required lambda * n_A * n_B hazard at each site.
        total = ra + rb + rate * na * bound
        if na == 0 or nb == 0:
            for j in range(h, end+1):
                out[j,0], out[j,1] = na, nb
            break
        t += np.random.exponential() / total
        while h <= end and t >= (1 << h):
            out[h,0], out[h,1] = na, nb
            h += 1
        if h > end:
            break
        choice = np.random.random()*total
        if choice >= ra+rb:
            site = a[3][np.random.randint(na)]
            if np.random.random()*bound < occ[site]:
                na = pop(a,na,site)
                nb = pop(b,nb,site)
                occ[site] -= 1
            continue
        is_a = choice < ra
        site = a[3][np.random.randint(na)] if is_a else b[3][np.random.randint(nb)]
        direction = np.random.randint(2*d)
        step = axis[direction//2]
        ix = (site//step)%L
        if direction % 2 == 0:
            target = site + (step if ix < L-1 else -(L-1)*step)
        else:
            target = site + (-step if ix > 0 else (L-1)*step)
        if is_a:
            na = pop(a,na,site)
            if rate == 0 and b[0][target] >= 0:
                nb = pop(b,nb,target)
                occ[target] -= 1
            else:
                na = push(a,na,target)
        else:
            nb = pop(b,nb,site)
            occ[site] -= 1
            if rate == 0 and a[0][target] >= 0:
                na = pop(a,na,target)
            else:
                nb = push(b,nb,target)
                occ[target] += 1
                bound = max(bound, occ[target])
        if audit:
            assert na - nb == aa - bb
            for state, count in ((a,na),(b,nb)):
                total_listed = 0
                for s in range(sites):
                    j = state[0][s]
                    prev = -1
                    while j >= 0:
                        assert j < count and state[2][j] == prev and state[3][j] == s
                        total_listed += 1
                        assert total_listed <= count
                        prev, j = j, state[1][j]
                assert total_listed == count
            assert np.all(np.bincount(b[3][:nb],minlength=sites)==occ)
            assert rate > 0 or not np.any((a[0]>=0)&(b[0]>=0))
    return aa, bb, out


# d, side, log2(maximum time), D_A, D_B, charge variance, reaction rate, boxes
DESIGN = [
    (1, 32768, 12, 1., 1., 1, 0., 48),
    (2, 512, 10, 1., 1., 1, 0., 48),
    (2, 512, 10, 1.5, .5, 1, 0., 48),
    (2, 512, 10, 1.5, .5, 4, 0., 48),
    (2, 512, 10, 1.5, .5, 1, 4., 48),
    (3, 112, 7, 1., 1., 1, 0., 32),
    (3, 112, 7, 1.5, .5, 1, 0., 32),
    (3, 160, 7, 1.5, .5, 1, 0., 24),
    (2, 1024, 12, 1., 1., 1, 0., 32),
    (2, 1024, 12, 1.5, .5, 1, 0., 32),
    (2, 1024, 12, 1.5, .5, 4, 0., 32),
    (2, 1024, 12, 1.5, .5, 1, 4., 32),
    (3, 208, 9, 1., 1., 1, 0., 16),
    (3, 208, 9, 1.5, .5, 1, 0., 16),
]


def run_case(args):
    group, cfg, rep = args
    dim, side, end, da, db, k, lam, _ = cfg
    seed = 271821 + 1000*group + rep
    aa,bb,n = simulate(seed,dim,side,end,da,db,k,lam)
    assert np.all(n[:,0]-n[:,1]==aa-bb) and (np.diff(n,axis=0)<=0).all()
    rho = n.mean(axis=1)/side**dim
    return [(group,rep,seed,dim,side,da,db,k,lam or "instant",aa,bb,2**j,
             *map(int,n[j]),r,r*(2**j)**(dim/4)/np.sqrt(k)) for j,r in enumerate(rho)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=8)
    parser.add_argument("--pilot",action="store_true")
    args=parser.parse_args()
    t0=time.time()
    for dim in (1,2,3):
        for lam in (0.,4.):
            simulate(66,dim,6,2,1.5,.5,2,lam,True)
    print("Small-box list and conservation tests passed", flush=True)
    out = HERE/("pilot.csv" if args.pilot else "boxes.csv")
    with ThreadPoolExecutor(args.workers) as pool, out.open("w",newline="") as fp:
        w=csv.writer(fp)
        w.writerow("group,rep,seed,d,side,DA,DB,v,lambda,A0,B0,t,A,B,rho,scaled".split(","))
        for i,cfg in enumerate(DESIGN):
            n=2 if args.pilot else cfg[-1]
            rows=list(pool.map(run_case, [(i,cfg,j) for j in range(n)]))
            for row in rows:
                w.writerows(row)
            fp.flush()
            print(i,cfg,np.mean([r[-1][-1] for r in rows]),round(time.time()-t0,1),flush=True)
