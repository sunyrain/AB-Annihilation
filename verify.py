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
        "research/build_notes.py",
        "research/Localized-Potentials.tex",
        "research/LocalizedPotentials.lean",
        "research/check_potentials.py",
        "research/output/pdf/Localized-Potentials.pdf",
        "research/Large-Strength.tex",
        "research/LargeStrength.lean",
        "research/check_strength.py",
        "research/Equal-Interface.tex",
        "research/EqualInterface.lean",
        "research/check_interface.py",
        "research/Pulse-Response.tex",
        "research/PulseResponse.lean",
        "research/check_pulse.py",
        "research/Amplitude-Response.tex",
        "research/AmplitudeResponse.lean",
        "research/check_amplitude.py",
        "research/Stieltjes-Strength.tex",
        "research/StieltjesStrength.lean",
        "research/check_stieltjes.py",
        "research/Subcritical-Response.tex",
        "research/SubcriticalResponse.lean",
        "research/check_subcritical.py",
        "research/Contrast-Gap.tex",
        "research/ContrastGap.lean",
        "research/check_contrast.py",
        "research/Sharper-Contrast.tex",
        "research/SharperContrast.lean",
        "research/check_sharper.py",
        "research/Layer-Cancellation.tex",
        "research/LayerCancellation.lean",
        "research/check_layer.py",
        "research/Quartic-Response.tex",
        "research/QuarticResponse.lean",
        "research/check_quartic.py",
        "research/Phase-Fraction.tex",
        "research/PhaseFraction.lean",
        "research/check_phase.py",
        "research/Slow-Endpoint.tex",
        "research/SlowEndpoint.lean",
        "research/check_slow_endpoint.py",
        "research/Immobile-Traps.tex",
        "research/ImmobileTraps.lean",
        "research/check_immobile.py",
        "research/Capacity-Limit.tex",
        "research/CapacityLimit.lean",
        "research/check_capacity.py",
        "research/Critical-Geometry.tex",
        "research/CriticalGeometry.lean",
        "research/check_geometry.py",
        "research/Contact-Transition.tex",
        "research/ContactTransition.lean",
        "research/check_transition.py",
        "research/Critical-Threshold.tex",
        "research/CriticalThreshold.lean",
        "research/check_threshold.py",
        "research/Hitting-Capacity.tex",
        "research/HittingCapacity.lean",
        "research/check_hitting.py",
        "research/Exact-Exponent.tex",
        "research/ExactExponent.lean",
        "research/check_exponent.py",
        "research/Contact-Gauge.tex",
        "research/ContactGauge.lean",
        "research/check_gauge.py",
        "research/Contact-Content.tex",
        "research/ContactContent.lean",
        "research/check_content.py",
        "research/Contact-Lifetimes.tex",
        "research/ContactLifetimes.lean",
        "research/check_lifetime.py",
        "research/Doubling-Contrast.tex",
        "research/DoublingContrast.lean",
        "research/check_doubling.py",
        "research/Fast-Regime.tex",
        "research/FastRegime.lean",
        "research/check_fast.py",
        "research/Slow-Transfer.tex",
        "research/SlowTransfer.lean",
        "research/check_slow.py",
        "research/Chaos-Limit.tex",
        "research/ChaosLimit.lean",
        "research/check_chaos.py",
        "research/Freezing-Law.tex",
        "research/FreezingLaw.lean",
        "research/check_freeze.py",
        "research/Stationary-Entrance.tex",
        "research/StationaryEntrance.lean",
        "research/check_entry.py",
        "research/Logarithmic-Freezing.tex",
        "research/LogarithmicFreezing.lean",
        "research/check_logfreeze.py",
        "research/Palm-Geometry.tex",
        "research/PalmGeometry.lean",
        "research/check_palm.py",
        "research/Unfrozen-Measure.tex",
        "research/UnfrozenMeasure.lean",
        "research/check_measure.py",
        "research/Typical-Entrance.tex",
        "research/TypicalEntrance.lean",
        "research/check_typical.py",
        "research/Uniform-Energy.tex",
        "research/UniformEnergy.lean",
        "research/check_uniformenergy.py",
        "research/Deterministic-Entrance.tex",
        "research/DeterministicEntrance.lean",
        "research/check_deterministic.py",
        "research/output/pdf/Deterministic-Entrance.pdf",
        "research/verification/logs/deterministic-20261220.txt",
        "research/output/pdf/Uniform-Energy.pdf",
        "research/verification/logs/uniformenergy-20261220.txt",
        "research/output/pdf/Typical-Entrance.pdf",
        "research/verification/logs/typical-20261220.txt",
        "research/output/pdf/Unfrozen-Measure.pdf",
        "research/verification/logs/measure-20261220.txt",
        "research/output/pdf/Palm-Geometry.pdf",
        "research/verification/logs/palm-20261220.txt",
        "research/output/pdf/Logarithmic-Freezing.pdf",
        "research/verification/logs/logfreeze-20261220.txt",
        "research/output/pdf/Stationary-Entrance.pdf",
        "research/verification/logs/entry-20261220.txt",
        "research/output/pdf/Freezing-Law.pdf",
        "research/verification/logs/freeze-20261220.txt",
        "research/output/pdf/Chaos-Limit.pdf",
        "research/verification/logs/chaos-20261220.txt",
        "research/output/pdf/Slow-Transfer.pdf",
        "research/verification/logs/slow-20261220.txt",
        "research/output/pdf/Fast-Regime.pdf",
        "research/verification/logs/fast-20261220.txt",
        "research/output/pdf/Doubling-Contrast.pdf",
        "research/verification/logs/doubling-20261220.txt",
        "research/output/pdf/Contact-Lifetimes.pdf",
        "research/verification/logs/lifetime-20261220.txt",
        "research/output/pdf/Contact-Content.pdf",
        "research/verification/logs/content-20261220.txt",
        "research/output/pdf/Contact-Gauge.pdf",
        "research/verification/logs/gauge-20261220.txt",
        "research/output/pdf/Exact-Exponent.pdf",
        "research/verification/logs/exponent-20261220.txt",
        "research/output/pdf/Hitting-Capacity.pdf",
        "research/verification/logs/hitting-20261220.txt",
        "research/output/pdf/Critical-Threshold.pdf",
        "research/verification/logs/threshold-20261220.txt",
        "research/output/pdf/Contact-Transition.pdf",
        "research/verification/logs/transition-20261220.txt",
        "research/output/pdf/Critical-Geometry.pdf",
        "research/verification/logs/geometry-20261220.txt",
        "research/output/pdf/Capacity-Limit.pdf",
        "research/verification/logs/capacity-20261220.txt",
        "research/output/pdf/Immobile-Traps.pdf",
        "research/verification/logs/immobile-20261220.txt",
        "research/output/pdf/Slow-Endpoint.pdf",
        "research/verification/logs/slow_endpoint-20261220.txt",
        "research/output/pdf/Phase-Fraction.pdf",
        "research/verification/logs/phase-20261220.txt",
        "research/output/pdf/Quartic-Response.pdf",
        "research/verification/logs/quartic-20261220.txt",
        "research/output/pdf/Layer-Cancellation.pdf",
        "research/verification/logs/layer-20261220.txt",
        "research/output/pdf/Sharper-Contrast.pdf",
        "research/verification/logs/sharper-20261220.txt",
        "research/output/pdf/Contrast-Gap.pdf",
        "research/verification/logs/contrast-20261220.txt",
        "research/output/pdf/Subcritical-Response.pdf",
        "research/verification/logs/subcritical-20261220.txt",
        "research/output/pdf/Stieltjes-Strength.pdf",
        "research/verification/logs/stieltjes-20261220.txt",
        "research/output/pdf/Amplitude-Response.pdf",
        "research/verification/logs/amplitude-20261220.txt",
        "research/output/pdf/Pulse-Response.pdf",
        "research/verification/logs/pulse-20261220.txt",
        "research/output/pdf/Equal-Interface.pdf",
        "research/verification/logs/interface-20261220.txt",
        "research/output/pdf/Large-Strength.pdf",
        "research/verification/logs/potentials-20261220.txt",
        "research/check_curvature.py",
        "research/curvature/quadrature.py",
        "research/curvature/sum.cpp",
        "research/curvature/sum.txt",
        "research/verification/logs/curvature-20261220.txt",
        "research/verification/logs/entrance-20261220.txt",
        "research/StrongCurvature.lean",
        "research/Strong-Curvature.tex",
        "research/output/pdf/Strong-Curvature.pdf",
        "research/check_wider.py",
        "research/WiderContrast.lean",
        "research/Wider-Contrast.tex",
        "research/output/pdf/Wider-Contrast.pdf",
        "research/check_strong.py",
        "research/StrongFluctuations.lean",
        "research/Strong-Fluctuations.tex",
        "research/output/pdf/Strong-Fluctuations.pdf",
        "research/check_relative.py",
        "research/RelativeLocality.lean",
        "research/Relative-Locality.tex",
        "research/output/pdf/Relative-Locality.pdf",
        "research/check_deficit.py",
        "research/check_uniform.py",
        "research/check_signed.py",
        "research/LocalDeficit.lean",
        "research/UniformEntrance.lean",
        "research/SignedTime.lean",
        "research/Local-Deficit.tex",
        "research/Uniform-Entrance.tex",
        "research/Signed-Time.tex",
        "research/output/pdf/Local-Deficit.pdf",
        "research/output/pdf/Uniform-Entrance.pdf",
        "research/output/pdf/Signed-Time.pdf",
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
        for test in ("entrance", "bands", "deficit", "uniform", "signed", "relative", "strong", "wider", "curvature", "potentials", "strength", "interface", "pulse", "amplitude", "stieltjes", "subcritical", "contrast", "sharper", "layer", "quartic", "phase", "slow_endpoint", "immobile", "capacity", "geometry", "transition", "threshold", "hitting", "exponent", "gauge", "content", "lifetime", "doubling", "fast", "slow", "chaos", "freeze", "entry", "logfreeze", "palm", "measure", "typical", "uniformenergy", "deterministic"):
            subprocess.run([*python, f"research/check_{test}.py"], cwd=ROOT, check=True)
    if args.experiments:
        subprocess.run([*python, "experiments/replay.py"], cwd=ROOT, check=True)
    if args.lean:
        subprocess.run([*python, "check.py", "--research"], cwd=ROOT / "lean", check=True)


if __name__ == "__main__":
    main()
