"""Verify the archive, or check the coefficient bounds in Appendices A-C."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
MOMENTS = ROOT / "calculations/tail/intervals.csv"
SUM = ROOT / "calculations/finite/sum.txt"


def run(*command):
    env = dict(os.environ, PYTHONUTF8="1", PYTHON=sys.executable)
    result = subprocess.run(command, cwd=ROOT, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout


def archive():
    files = set()
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or path in files or not path.is_file():
            raise SystemExit(f"Invalid or missing manifest entry: {name}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        files.add(path)
    if not {MOMENTS, SUM, ROOT / "README.md"} <= files:
        raise SystemExit("Incomplete manifest")
    print(f"Verified SHA-256 for {len(files)} files.", flush=True)
    with TemporaryDirectory() as tmp:
        run(sys.executable, "calculations/literature/audit.py", "--out", tmp)
        for name in ("catalog_hits.tsv", "catalog_sources.tsv"):
            if (ROOT / "calculations/literature" / name).read_bytes() != (Path(tmp) / name).read_bytes():
                raise SystemExit(f"Regenerated table differs: {name}")
    print("Local literature tables checked. No RSS snapshots downloaded.")


def compare_inputs(moments, quad):
    from flint import arb, ctx
    ctx.prec = 128

    def overlap(a, b, label):
        x, y = arb(a.strip()), arb(b.strip())
        if not (x.is_finite() and y.is_finite() and x.overlaps(y)):
            raise ArithmeticError(f"Inconsistent enclosures for {label}: {x} and {y}")

    overlap(quad.read_text(), SUM.read_text(), "quadrature")
    with moments.open(newline="") as fresh, MOMENTS.open(newline="") as saved:
        new, old = csv.reader(fresh), csv.reader(saved)
        header = next(old)
        if next(new) != header:
            raise ValueError("Moment columns changed")
        count = 0
        for count, (a, b) in enumerate(zip(new, old, strict=True), start=1):
            if a[0] != b[0] or a[0] != str(count):
                raise ValueError(f"Unexpected moment order at row {count}")
            for key, x, y in zip(header[1:], a[1:], b[1:], strict=True):
                overlap(x, y, f"n={count}, {key}")
        if count != 96:
            raise ValueError("Expected 96 moment rows")
    print("All 96 moment rows and the quadrature overlap the reference enclosures.", flush=True)


def recompute(cpp):
    if cpp and not sys.platform.startswith("linux"):
        raise SystemExit("The C++ runner requires Linux. Use --full on this platform.")
    with TemporaryDirectory() as tmp:
        moments, quad = Path(tmp) / "intervals.csv", Path(tmp) / "sum.txt"
        run(sys.executable, "calculations/critical/verify_conditional.py")
        run(sys.executable, "calculations/tail/certify_tail.py", "--out", tmp)
        print("Recomputing the 156 by 156 Gauss-Legendre sum...", flush=True)
        command = ["bash", "calculations/finite/run.sh"] if cpp else [sys.executable, "calculations/finite/quadrature.py"]
        quad.write_text(run(*command), encoding="ascii")
        compare_inputs(moments, quad)
        run(sys.executable, "calculations/finite/verify.py", quad, "--moments", moments)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--archive", action="store_true", help="check hashes and local metadata, standard library only")
    mode.add_argument("--full", action="store_true", help="recompute all enclosures with python-flint")
    mode.add_argument("--cpp", action="store_true", help="full check with C++/OpenMP quadrature on Linux")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable assertions by removing -O and PYTHONOPTIMIZE.")
    if args.archive:
        archive()
        return
    try:
        import flint
    except ImportError:
        parser.error("Install python-flint with python -m pip install -r requirements.txt")
    print("python-flint", flint.__version__, flush=True)
    if args.full or args.cpp:
        recompute(args.cpp)
    else:
        print("Using saved moments and quadrature.", flush=True)
        run(sys.executable, "calculations/finite/verify.py")


if __name__ == "__main__":
    main()
