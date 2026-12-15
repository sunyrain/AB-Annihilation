# Reproducing the v7 calculations

[English overview](../README.md) · [中文说明](../README.zh-CN.md) · [Paper](../AB_Density_Amplitude.pdf) · [Lean](../lean/README.md)

Run commands from the repository root. The archive check needs only Python 3.10 or newer. The numerical checks use [python-flint 0.9.0](../requirements.txt). Keep assertions enabled and unset `PYTHONOPTIMIZE`.

```sh
python verify.py --archive
python -m venv .venv
```

Activate the environment with `.venv\Scripts\Activate.ps1` in PowerShell or `source .venv/bin/activate` in Bash. If PowerShell blocks activation, use `.\.venv\Scripts\python.exe` in place of `python` for the remaining commands.

```sh
python -m pip install -r requirements.txt
python verify.py
python verify.py --full
```

The quick check uses the stored [quadrature](../finite/sum.txt) and [moment table](../tail/intervals.csv). The full run writes its new inputs to a temporary directory, checks that the corresponding intervals overlap and passes the **new** inputs to the final calculation. To limit the number of quadrature processes, set `AB_WORKERS` to a positive integer. The default is at most eight.

## What to check in the output

The decomposition $\kappa=A+B$ is [equation (28)](../source/AB_Density_Amplitude.tex#L553-L569). Here $A$ and $B$ denote contributions to the coefficient.

| Step | Program | Required comparison |
| --- | --- | --- |
| Conditional projection, Appendix A | [verify_conditional.py](../critical/verify_conditional.py) | Four scalar sums at 80 bits and bounds on their remainders give $A>0.2375$ |
| Hermite tails, Appendix B | [certify_tail.py](../tail/certify_tail.py) | Integrate through order 1024 and add analytic remainders. The first 96 rows supply the projection checks |
| Tensor Gauss–Legendre rule, Appendix C | [quadrature.py](../finite/quadrature.py) or [sum.cpp](../finite/sum.cpp) | At 120 bits with $156\times156$ nodes, the sum before the factor $2/\pi$ and the shift lies between $-0.028894717$ and $-0.028894715$ |
| Error estimates and combination | [verify.py in finite](../finite/verify.py) | Check the Bernstein ellipse, Gauss error, projections and shift. The finite term exceeds $-0.0620711$ and the truncation loss is below $0.01590$, giving $B>-0.0780$ |

The rounded bounds imply $\kappa>0.2375-0.0780=0.1595>5/32$. The printed ball near `0.15995174` encloses the computed **lower certificate**. It does not enclose the unknown coefficient itself.

Compare the [portable Python output](verification-python.txt) with the [Linux C++ reference](../verification.txt). Both implementations use Arb in FLINT. The last digits of the printed radii may differ. Overlap is a consistency check. Each run must also pass the mathematical inequalities.

### Original Linux implementation

On Linux x86-64 LP64 with Bash, GNU C++17 and OpenMP, run `bash verify_all.sh` or `python verify.py --cpp`. [The build script](../finite/run.sh) first looks for system FLINT 3 headers. Set `FLINT_MODE=system` to require the development library, or `FLINT_MODE=wheel` to use the shared library in the pinned Linux wheel. `OMP_NUM_THREADS` controls the thread count. [Reference build details](../finite/builds.txt) list the tested library versions.

### Files and provenance

- [SHA256SUMS](../SHA256SUMS) covers the repository snapshot except the manifest itself. Check it with `python verify.py --archive` or `sha256sum -c SHA256SUMS`. The Python command also regenerates the two monthly catalog tables and checks the local RSS index. It does not fetch RSS abstracts. See the [screening record](../literature/README.md) for the optional XML replay and gaps in coverage.
- To retain a new table, run `python tail/certify_tail.py --out build/tail`. Running this component without `--out` overwrites its two adjacent reference files.
- [The GitHub workflow](../.github/workflows/verify.yml) is started manually. It runs both numerical implementations on Linux and checks the Lean modules in a separate job.

## Build the PDFs

Use pdfLaTeX with Latin Modern, AMS, microtype, titlesec, booktabs and fancyhdr for the paper. The Chinese guide uses XeLaTeX, fontspec and xeCJK. It selects SimSun and Microsoft YaHei when available, then Noto CJK SC or Fandol. Both sources include all their references. Run each engine twice.

```sh
python -c "from pathlib import Path; Path('build').mkdir(exist_ok=True)"
pdflatex -halt-on-error -output-directory=build source/AB_Density_Amplitude.tex
pdflatex -halt-on-error -output-directory=build source/AB_Density_Amplitude.tex
xelatex -halt-on-error -output-directory=build source/AB_Review_CN_v7.tex
xelatex -halt-on-error -output-directory=build source/AB_Review_CN_v7.tex
```

The [paper](../AB_Density_Amplitude.pdf) has 24 pages and the [guide](../AB_Review_CN_v7.pdf) has three. Fonts, engine versions and timestamps can affect the output bytes. Run `python docs/figures.py` to regenerate the four README illustrations with the Python standard library.
