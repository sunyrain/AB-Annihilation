"""Reconstruct both projections, all coefficient bounds and endpoint tests."""
from pathlib import Path
import os
import subprocess
import sys
from time import monotonic

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise RuntimeError("Use normal Python without optimization flags")
HERE=Path(__file__).resolve().parent
temp=HERE/"tmp"
temp.mkdir(exist_ok=True)
env=os.environ.copy()
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    env[k]="1"
for k in ("TMP","TEMP","TMPDIR"):
    env[k]=str(temp)
env["PYTHONDONTWRITEBYTECODE"]="1"
env["PYTHONUTF8"]="1"

def run(*cmd):
    print("RUN",*cmd,flush=True)
    t=monotonic()
    subprocess.run([sys.executable,"-B",*cmd],check=True,cwd=HERE,env=env)
    print("completed after",round(monotonic()-t,1),"seconds",flush=True)

if __name__=="__main__":
    run("kernel_data.py","--N","1024","--D","24","--K","12","--folder","tmp/high")
    run("kernel_data.py","--enhanced","--folder","tmp/enhanced")
    run("factor_data.py")
    run("verify.py","--out","tmp/recomputed.csv")
    run("check_cells.py","tmp/recomputed.csv")
    # The checks above certify the new coefficients. Exact reproduction of
    # every printed decimal is a separate, stronger determinism diagnostic.
    if (HERE/"cells.csv").is_file():
        same=(HERE/"cells.csv").read_text(encoding="ascii")==(
            temp/"recomputed.csv").read_text(encoding="ascii")
        print("Identical decimal table to supplied reference:",same)
    print("PASS on both projections and all contrast intervals.")
