"""Recheck every proof file and its public theorem dependencies."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("Contact", "Direct", "Order", "Encounters", "Response", "Locality", "Slice", "KernelAlgebra", "MixedHeat",
           "Ellipse", "Bounds", "Remainder", "Entrance")
RESEARCH = ("CriticalBands", "LocalDeficit", "UniformEntrance", "SignedTime", "RelativeLocality", "StrongFluctuations", "WiderContrast", "StrongCurvature", "LocalizedPotentials", "LargeStrength", "EqualInterface", "PulseResponse", "AmplitudeResponse", "StieltjesStrength", "SubcriticalResponse", "ContrastGap", "SharperContrast", "LayerCancellation", "QuarticResponse", "PhaseFraction", "SlowEndpoint", "ImmobileTraps", "CapacityLimit", "CriticalGeometry", "ContactTransition", "CriticalThreshold", "HittingCapacity", "ExactExponent", "ContactGauge", "ContactContent", "ContactLifetimes", "DoublingContrast", "FastRegime", "SlowTransfer", "ChaosLimit", "FreezingLaw", "StationaryEntrance", "LogarithmicFreezing", "PalmGeometry", "UnfrozenMeasure", "TypicalEntrance", "UniformEnergy", "DeterministicEntrance")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def audit(module, source, output):
    namespace = re.search(r"^namespace (\S+)", source, re.M).group(1)
    names = re.findall(r"^(?:theorem|lemma) (\w+)", source, re.M)
    expected = {f"{namespace}.{name}" for name in names}
    seen = set()
    for name, claims in REPORT.findall(output):
        extra = {s.strip() for s in claims.split(",")} - ALLOWED
        if extra or name in seen:
            raise SystemExit(f"Unexpected or repeated axiom report for {name}: {claims}")
        seen.add(name)
    if not expected or expected != seen:
        raise SystemExit(f"{module}: missing {expected - seen}, unexpected {seen - expected}")
    return len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and lake")
    parser.add_argument("--fetch", action="store_true", help="fetch imported Mathlib modules")
    parser.add_argument("--research", action="store_true", help="also audit the supplemental research notes")
    args = parser.parse_args()
    mode = os.environ.get("AB_LEAN_ENV", "lake")
    if mode not in {"lake", "path"} or (mode == "path" and args.fetch):
        parser.error("Use AB_LEAN_ENV=lake for --fetch, or path for a prebuilt LEAN_PATH.")
    if args.lean_bin:
        os.environ["PATH"] = str(args.lean_bin.resolve(strict=True)) + os.pathsep + os.environ["PATH"]
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    os.environ.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    exe = shutil.which("lake" if mode == "lake" else "lean")
    if not exe:
        raise SystemExit("Install the toolchain in lean-toolchain or pass --lean-bin.")
    cmd = [exe, "env", "lean"] if mode == "lake" else [exe]
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if {p.stem for p in ROOT.glob("*.lean")} != set(MODULES):
        raise SystemExit("The proof file list differs from the audit list.")
    sources = {m: (ROOT / f"{m}.lean").read_text(encoding="utf-8") for m in MODULES}
    if args.research:
        research = ROOT.parent / "research"
        if {p.stem for p in research.glob("*.lean")} != set(RESEARCH):
            raise SystemExit("The research proof file list differs from the audit list.")
        for stem in RESEARCH:
            sources["../research/" + stem] = (research / (stem + ".lean")).read_text(encoding="utf-8")
    if args.fetch:
        imports = sorted(set(re.findall(r"^import (Mathlib\.[.\w]+)$",
                                        "\n".join(sources.values()), re.M)))
        subprocess.run([exe, "exe", "cache", "get", *imports], cwd=ROOT, check=True)

    def run(*options):
        result = subprocess.run([*cmd, *options], cwd=ROOT, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        return result.stdout

    if f"version {version}," not in run("--version"):
        raise SystemExit(f"Expected Lean {version}.")
    total = 0
    for module, source in sources.items():
        print(f"--- {module}.lean", flush=True)
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", source):
            raise SystemExit(f"Unexpected proof shortcut or local axiom in {module}.")
        result = run("--trust=0", "-DwarningAsError=true", f"{module}.lean")
        total += audit(module, source, result)
        if module == MODULES[-1] and total != 106:
            raise SystemExit(f"Expected 106 original public theorems, found {total}.")
    if args.research and total != 1286:
        raise SystemExit(f"Expected 106 original and 1180 supplemental theorems, found {total}.")
    print(f"Checked {total} public theorems in {len(sources)} files.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
