"""Paired-in-time, independent-across-boxes percentile bootstrap."""
from pathlib import Path
import csv
import numpy as np
from annihilation import DESIGN

HERE = Path(__file__).resolve().parent
REPS = 10000


def summarize(a, draws, name):
    q = np.quantile(draws, [.025, .975])
    return {name: a, name+"_lo": q[0], name+"_hi": q[1]}


def save(name, rows):
    with (HERE/name).open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)


def main():
    rng = np.random.default_rng(7191)
    with (HERE/"boxes.csv").open() as fp:
        records = list(csv.DictReader(fp))
    assert len(records) == sum((cfg[2]+1)*cfg[-1] for cfg in DESIGN)
    output, pairs, curves, ends = [], [], [], {}
    for i, (d,L,k,da,db,v,rate,n) in enumerate(DESIGN):
        rs = [r for r in records if int(r["group"]) == i]
        for j,r in enumerate(rs):
            assert int(r["rep"]) == j//(k+1) and int(r["t"]) == 2**(j%(k+1))
            assert int(r["A"])-int(r["B"]) == int(r["A0"])-int(r["B0"])
        x = np.array([float(r["rho"]) for r in rs]).reshape(n, k+1)
        t = 2.**np.arange(k+1)
        mean = x.mean(0)
        sims = x[rng.integers(n, size=(REPS, n))].mean(1)
        base = dict(group=i, d=d, side=L, DA=da, DB=db, v=v, rate=rate or "instant", boxes=n)
        c = (8*np.pi*da)**(-d/4)/np.sqrt(2*np.pi) if da == db else None
        for j in range(k+1):
            scale = t[j]**(d/4)/np.sqrt(v)
            row = dict(**base, time=int(t[j]), equal_limit=c, exponent_target=d/4)
            row.update(summarize(mean[j], sims[:,j], "density"))
            row.update(summarize(mean[j]*scale, sims[:,j]*scale, "amplitude"))
            if j >= 4:
                alpha = lambda a: np.log(a[...,j-4]/a[...,j])/np.log(16)
                row.update(summarize(alpha(mean), alpha(sims), "exponent"))
            else:
                row.update(dict(exponent=None, exponent_lo=None, exponent_hi=None))
            curves.append(row)
        output.append(row)
        ends[i] = mean[-1], sims[:,-1]
        print(i, round(row["exponent"], 4), round(row["amplitude"], 5), c)
    for label,a,b,target in [("variance",3,2,2), ("reaction",4,2,1), ("size",7,6,1),
                             ("variance",10,9,2), ("reaction",11,9,1),
                             ("unequal_equal",9,8,None), ("unequal_equal",13,12,None)]:
        p, q = ends[a], ends[b]
        pair = dict(test=label, numerator=a, denominator=b, time=output[a]["time"],
                    limiting_ratio=target, **summarize(p[0]/q[0], p[1]/q[1], "ratio"))
        print(label,round(pair["ratio"],4),round(pair["ratio_lo"],4),round(pair["ratio_hi"],4))
        pairs.append(pair)
    save("summary.csv", output)
    save("contrasts.csv", pairs)
    save("curves.csv", curves)


if __name__ == "__main__":
    main()
