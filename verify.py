"""Check the archived files and optionally run the calculations and Lean proofs."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def required_files():
    """Include each local TeX input and each declared Lake root in the release."""
    names = {"AB-Annihilation.pdf", "source/main.tex", "source/build.py", "README.md",
             "CITATION.cff", "lean/lean-toolchain", "lean/checks.txt", "lean/lakefile.toml",
             "lean/check.py", "verify.py", "supplement/AB-Annihilation-Guide.tex",
             "supplement/AB-Annihilation-Guide.pdf"}
    manuscript = (ROOT / "source/main.tex").read_text(encoding="utf-8")
    names.update(f"source/{stem}.tex" for stem in re.findall(r"\\input\{([\w-]+)\}", manuscript))
    lake = (ROOT / "lean/lakefile.toml").read_text(encoding="utf-8")
    roots = re.search(r"(?m)^roots\s*=\s*\[([^\]]+)\]", lake)
    if not roots:
        raise SystemExit("Missing Lake roots in lean/lakefile.toml")
    names.update(f"lean/{stem}.lean" for stem in re.findall(r'"(\w+)"', roots[1]))
    names.update({
        "research/check_entrance.py",
        "research/Entrance-Energies.pdf",
        "research/Entrance-Energies.tex",
        "research/Critical-Bands.pdf",
        "research/Critical-Bands.tex",
        "research/check_bands.py",
        "research/CriticalBands.lean",
        "research/README.md",
        "experiments/requirements.txt",
        "experiments/README.md",
        "experiments/replay.py",
    })
    return names


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if path in seen or not path.is_relative_to(ROOT) or not path.is_file():
            raise SystemExit(f"Invalid or missing path: {name}")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        seen.add(path)
    for name in sorted(required_files()):
        if ROOT / name not in seen:
            raise SystemExit(f"Missing manifest entry: {name}")
    print(f"Verified {len(seen)} files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rerun the numerical or symbolic checks")
    parser.add_argument("--lean", action="store_true", help="check formal proofs using the pinned toolchain")
    parser.add_argument("--experiments", action="store_true", help="regenerate the exploratory tables in temporary storage")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Please enable Python assertions.")
    check_files()
    python = [sys.executable, "-B"]
    if args.full:
        subprocess.run([*python, "checks/reproduce.py", "--full"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_entrance.py"], cwd=ROOT, check=True)
        subprocess.run([*python, "research/check_bands.py"], cwd=ROOT, check=True)
    if args.experiments:
        subprocess.run([*python, "experiments/replay.py"], cwd=ROOT, check=True)
    if args.lean:
        subprocess.run([*python, "check.py"], cwd=ROOT / "lean", check=True)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                        "../research/CriticalBands.lean"], cwd=ROOT / "lean", check=True)


if __name__ == "__main__":
    main()
