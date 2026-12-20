"""Independent tensor quadrature in the four-dimensional mixed coefficient.

The optional C++ route uses the pinned FLINT wheel on macOS or Linux.
Use Python on other platforms. Set AB_WORKERS to control parallelism.
"""
from argparse import ArgumentParser
from functools import cache
from math import factorial, prod
from multiprocessing import Pool
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import flint
from flint import arb, ctx

ctx.prec = 128
RECTANGLES = ((1,111,2,28,184), (113,255,2,6,148), (1,7,30,224,148))


@cache
def points(length,high,first):
    out = []
    for h in range(length):
        t,wt = arb.legendre_p_root(length,h,weight=True)
        z = (1+t)/2
        cap = arb(10**14-1)/(10**14+1) if first else arb(1)
        x = cap*z**3*(4-3*z)
        v = 1-x*x
        w = [None,cap*wt*6*z*z*(1-z)*(1+x)]
        for _ in range(2,high+1):
            w.append(w[-1]*v)
        out.append((x,w))
    return out


@cache
def terms(m,n):
    def odd(j):
        return prod(range(j,0,-2))
    def weight(k):
        top = (-1)**(k+1)*odd(m-2)*odd(n-3)*odd(m+n-2*k-2)
        return arb(top)/(factorial(k)*factorial(m-k)*factorial(n-k))
    return [(m-k,n-k,k,weight(k)) for k in range(min(m,n)+1)]


def row(task):
    (m0,m1,n0,n1,length),j = task
    x,wx = points(length,m1,True)[j]
    dx = [1+i*x for i in range(m1+1)]
    total = arb(0)
    for y,wy in points(length,n1,False):
        dy = [1+i*y for i in range(n1+1)]
        q = 1+x*y
        u,v = (1-x)/q,(1+y)/q
        s = [q**(-2*k) for k in range(min(m1,n1)+1)]
        hh = [3*k*k*u*v for k in range(len(s))]
        for m in range(m0,m1+1,2):
            for n in range(n0,n1+1,2):
                value = arb(0)
                for i,l,k,c in terms(m,n):
                    d = dx[i]*dy[l]+k*(x*v*dy[l]+y*u*dx[i])
                    a = i*l+k*(i*u+l*v)
                    value += s[k]*(2*a+hh[k]/d)*c/(d*d*d)
                total += wx[m]*wy[n]*value
    return str(2*total)


def compiled():
    here = Path(__file__).resolve().parent
    prefix = Path(flint.__file__).resolve().parent
    if sys.platform=="darwin":
        folder,pattern = prefix/".dylibs","libflint*.dylib"
    elif sys.platform.startswith("linux"):
        folder,pattern = prefix.parent/"python_flint.libs","libflint*.so*"
    else:
        raise SystemExit("Use the default Python implementation on this platform.")
    libs = list(folder.glob(pattern))
    if len(libs)!=1:
        raise SystemExit("Could not identify a unique pinned FLINT library. Use Python instead.")
    with TemporaryDirectory() as root:
        target = Path(root)/"sum"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3","-pthread",
                        str(here/"sum.cpp"),str(libs[0]),"-Wl,-rpath,"+str(folder),
                        "-o",str(target)],check=True)
        env = dict(os.environ)
        env["DYLD_LIBRARY_PATH" if sys.platform=="darwin" else "LD_LIBRARY_PATH"]=str(folder)
        subprocess.run([str(target)],env=env,check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cpp",action="store_true")
    args = parser.parse_args()
    if args.cpp:
        compiled()
        return
    workers = int(os.environ.get("AB_WORKERS","1"))
    with Pool(workers) as pool:
        for rect in RECTANGLES:
            vals = pool.map(row,[(rect,j) for j in range(rect[-1])])
            print(sum(map(arb,vals)),flush=True)


if __name__=="__main__":
    main()
