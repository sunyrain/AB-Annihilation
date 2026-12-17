# Reproducing the calculations

[Overview](../README.md) · [Paper](../AB-Annihilation.pdf) · [Lean](../lean/README.md)

Run commands from the repository root. The archive check needs only Python 3.10 or newer. The numerical checks use [python-flint 0.9.0](../requirements.txt). Keep assertions enabled and unset `PYTHONOPTIMIZE`.

```sh
python verify.py
python -m venv .venv
```

Activate the environment with `.venv\Scripts\Activate.ps1` in PowerShell or `source .venv/bin/activate` in Bash. If PowerShell blocks activation, use `.\.venv\Scripts\python.exe` in place of `python` for the remaining commands.

```sh
python -m pip install -r requirements.txt
python checks/reproduce.py
python verify.py --full
```

The quick check uses the stored [quadrature](../calculations/finite/sum.txt) and [moment table](../calculations/tail/intervals.csv). The full run writes its new inputs to a temporary directory, checks that the corresponding intervals overlap and passes the **new** inputs to the final calculation. To limit the number of quadrature processes, set `AB_WORKERS` to a positive integer. The default is at most eight.

## What to check in the output

The decomposition $\kappa=A+B$ is [equation (52)](../source/main.tex#L580-L596). Here $A$ and $B$ denote contributions to the coefficient.

| Step | Program | Required comparison |
| --- | --- | --- |
| Conditional projection, Appendix A | [verify_conditional.py](../calculations/critical/verify_conditional.py) | Seven sums through index 383 at 80 bits. Gradient and trace-free Hessian tests give $A\ge\Gamma>0.2399$ |
| Hermite tails, Appendix B | [certify_tail.py](../calculations/tail/certify_tail.py) | Integrate through order 1024 and add analytic remainders. The first 128 rows supply the projection checks |
| Upper bound for the conditional term | [finite/verify.py](../calculations/finite/verify.py) | Subtract the radial and two quadratic contributions from the weighted variance. This gives $A<0.2549$ |
| Tensor Gauss–Legendre rule, Appendix C | [quadrature.py](../calculations/finite/quadrature.py) or [sum.cpp](../calculations/finite/sum.cpp) | At 176 bits with $232\times232$ nodes the sum before $2/\pi$ and the shift is between $-0.047475537$ and $-0.047475536$ |
| Mixed term and sign change | [finite/verify.py](../calculations/finite/verify.py) | The finite part is in $(-0.062301,-0.062300)$. The truncation loss is below $0.00633$, giving $-0.0687<B<-0.0559$ |

The rounded bounds give **$0.1712<\kappa<0.199$**. The separate one-sided bound in [Section 11.5](../source/contrast.tex) implies $(R-R_{\rm LC})/r^2>1/500$ for $0<|r|\le 10^{-3}$. The printed number near $0.00228724$ encloses the value of a lower bound at the right endpoint. It is not an estimate of the true gap.

Compare the [portable Python output](../checks/verification-python.txt) with the [C++ output](../checks/verification.txt) and the [build record](../calculations/finite/builds.txt). Both implementations use Arb in FLINT. The last digits of the printed radii can differ. Overlap checks consistency. Each run must also pass the mathematical inequalities. The proofs of the analytic error bounds and their correspondence with the software require separate review.

### Alternative C++ quadrature

On Linux x86-64 LP64 with Bash, GNU C++17 and OpenMP, run `bash checks/verify_all.sh` or `python checks/reproduce.py --cpp`. [The build script](../calculations/finite/run.sh) first looks for system FLINT 3 headers. Set `FLINT_MODE=system` to require the development library, or `FLINT_MODE=wheel` to use the library in the pinned Linux wheel. `OMP_NUM_THREADS` controls the thread count.

On Windows x64 the runner uses the pinned Python wheel and a local Zig executable with its C++17 compiler. Put Zig on `PATH` or point the `ZIG` environment variable at `zig.exe`. With the Python environment active, run the following in PowerShell.

```powershell
$env:AB_WORKERS = '8'
python checks/reproduce.py --cpp
```

The runner generates an import library for the wheel's FLINT DLL and compiles the same C++ source in a temporary directory. It uses C++17 threads on Windows. To use only Python and the wheel on either platform, run `python verify.py --full` instead.

### Files and provenance

- [SHA256SUMS.txt](../SHA256SUMS.txt) covers the repository snapshot except the manifest itself. Check it with `python verify.py` or `sha256sum -c SHA256SUMS.txt`. The command `python checks/reproduce.py --archive` regenerates the two monthly catalog tables and checks the local RSS index. It does not fetch RSS abstracts. See the [screening record](../calculations/literature/README.md) for the optional XML replay and gaps in coverage.
- To retain a new table, run `python calculations/tail/certify_tail.py --out build/tail`. Running this component without `--out` overwrites its two adjacent reference files.
- [The GitHub workflow](../.github/workflows/verify.yml) is started manually. It runs both numerical implementations on Linux and checks the Lean modules in a separate job.

## Build the PDFs

Use pdfLaTeX with Latin Modern, AMS, microtype, titlesec, booktabs and fancyhdr. The manuscript includes the other files in [source](../source/). Keep them together. The build script uses three passes, checks the last log and puts the result in `build/AB-Annihilation.pdf`. These commands leave both archived PDFs intact.

```sh
python source/build.py
pdflatex -no-shell-escape -halt-on-error -output-directory=build supplement/AB-Annihilation-Guide.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build supplement/AB-Annihilation-Guide.tex
```

The [paper](../AB-Annihilation.pdf) has 59 pages and the [guide](../supplement/AB-Annihilation-Guide.pdf) has five. Fonts, engine versions and timestamps can affect the output bytes. Run `python docs/figures.py` to regenerate the two README illustrations with the Python standard library.
