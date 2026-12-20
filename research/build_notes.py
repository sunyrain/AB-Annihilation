"""Build the December 20 research notes without overwriting the review PDFs."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGET = HERE.parent / "build" / "research"
NOTES = {"Local-Deficit": 9, "Uniform-Entrance": 15, "Signed-Time": 8, "Relative-Locality": 14, "Strong-Fluctuations": 13, "Wider-Contrast": 13, "Strong-Curvature": 24, "Localized-Potentials": 15, "Deterministic-Entrance": 13, "Uniform-Energy": 54, "Typical-Entrance": 31, "Unfrozen-Measure": 34, "Palm-Geometry": 27, "Logarithmic-Freezing": 42, "Stationary-Entrance": 26, "Freezing-Law": 34, "Chaos-Limit": 34, "Slow-Transfer": 47, "Fast-Regime": 39, "Doubling-Contrast": 29, "Contact-Lifetimes": 49, "Contact-Content": 22, "Contact-Gauge": 27, "Exact-Exponent": 20, "Hitting-Capacity": 35, "Critical-Threshold": 36, "Contact-Transition": 23, "Critical-Geometry": 16, "Capacity-Limit": 28, "Immobile-Traps": 36, "Slow-Endpoint": 24, "Phase-Fraction": 23, "Quartic-Response": 39, "Layer-Cancellation": 24, "Sharper-Contrast": 21, "Contrast-Gap": 19, "Subcritical-Response": 15, "Stieltjes-Strength": 17, "Amplitude-Response": 10, "Pulse-Response": 12, "Equal-Interface": 15, "Large-Strength": 12}
PROBLEMS = re.compile(r"Overfull|Missing character|There were undefined references|"
                      r"multiply defined|Label\(s\) may have changed|LaTeX Warning|"
                      r"Package hyperref Warning")


def main():
    TARGET.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=TARGET) as work:
        for name, pages in NOTES.items():
            command = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                       "-halt-on-error", "-file-line-error", "-output-directory=" + work,
                       name + ".tex"]
            for _ in range(2):
                result = subprocess.run(command, cwd=HERE, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
                if result.returncode:
                    print(result.stdout)
                    raise SystemExit(result.returncode)
            log = (Path(work) / (name + ".log")).read_text(encoding="utf-8", errors="replace")
            problems = [line for line in log.splitlines() if PROBLEMS.search(line)]
            if problems or not re.search(rf"\({pages} pages,", log):
                print("\n".join(problems))
                raise SystemExit(f"Check {name} for overflow, warnings or changed page count.")
            shutil.copy2(Path(work) / (name + ".pdf"), TARGET)
            print(f"Built {name}.pdf ({pages} pages) in build/research", flush=True)


if __name__ == "__main__":
    main()
