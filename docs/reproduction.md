# Reproducing the calculations

[Overview](../README.md) · [Paper](../AB-Annihilation.pdf) · [Lean](../lean/README.md)

Run commands from the repository root. The archive check needs only Python 3.10 or newer. The [pinned packages](../requirements.txt) include python-flint 0.9.0 for interval tests and SymPy 1.14.0 with mpmath 1.3.0 for the newer symbolic and high-precision checks. Keep assertions enabled and unset `PYTHONOPTIMIZE`.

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

## Four-dimensional research supplements

For the [20 December notes](../research/README.md), the following checks need only Python with assertions enabled.

~~~sh
python -B research/check_deficit.py
python -B research/check_uniform.py
python -B research/check_signed.py
python -B research/check_relative.py
python -B research/check_wider.py
python -B research/check_strong.py
python -B research/check_potentials.py
python -B research/check_strength.py
python -B research/check_interface.py
python -B research/check_pulse.py
python -B research/check_amplitude.py
python -B research/check_stieltjes.py
python -B research/check_subcritical.py
python -B research/check_contrast.py
python -B research/check_sharper.py
python -B research/check_layer.py
python -B research/check_quartic.py
python -B research/check_phase.py
python -B research/check_slow_endpoint.py
python -B research/check_immobile.py
python -B research/check_capacity.py
python -B research/check_geometry.py
python -B research/check_transition.py
python -B research/check_threshold.py
python -B research/check_hitting.py
python -B research/check_exponent.py
python -B research/check_gauge.py
python -B research/check_content.py
python -B research/check_lifetime.py
python -B research/check_doubling.py
python -B research/check_fast.py
python -B research/check_slow.py
python -B research/check_chaos.py
python -B research/check_freeze.py
python -B research/check_entry.py
python -B research/check_logfreeze.py
python -B research/check_palm.py
python -B research/check_measure.py
python -B research/check_typical.py
python -B research/check_uniformenergy.py
python -B research/check_deterministic.py
~~~

The scalar tests use exact fractions or Python–FLINT interval comparisons. The larger four-dimensional interval uses 160-bit arithmetic for its exponential, integral and ratio bounds. The three-dimensional comparison uses the same precision and the original moment table. The interface check separately uses Python–FLINT ball arithmetic to enclose two ordinary differential equations. The strength dependence check uses the same library for 36-point product rules, with rational verification of the denominator bounds and the coordinate substitutions. The grid samples do not prove identities away from the grid. Printed decimals are approximate. The same checks run at the end of `python verify.py --full`. With the pinned [Lean setup](../lean/README.md), use `python verify.py --lean` for the 106 original statements plus the 1180 supplemental statements. The audit uses `--trust=0` and the same axiom whitelist for all 56 files. Use `python lean/check.py --research --fetch` to include the supplemental files while obtaining the cache. These checks address scalar implications. The limiting PDE, weak derivatives, switching estimates and probabilistic arguments remain subject to review.

### Strong-noise curvature in dimension four

The [curvature check](../research/check_curvature.py) uses the pinned Python FLINT wheel. It recomputes the one-dimensional integrals, projection and error bounds and reads the three [stored ball sums](../research/curvature/sum.txt). This check is included in `python verify.py --full`. To regenerate the tensor rules independently, run

~~~sh
mkdir -p build
python -B research/curvature/quadrature.py > build/mixed-4d.txt
python -B research/check_curvature.py --sum build/mixed-4d.txt
~~~

The quadrature uses one worker by default. Set `AB_WORKERS` to a positive integer for parallelism. On macOS or Linux with the pinned wheel, the optional `--cpp` flag compiles [sum.cpp](../research/curvature/sum.cpp) with a C++17 compiler. The [paper](../research/output/pdf/Strong-Curvature.pdf) gives the three rectangle sizes, cutoffs and analytic error bounds.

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

For the research drafts dated 20 December run `python -B research/build_notes.py` with pdfLaTeX, Latin Modern, AMS, enumitem, microtype, booktabs, geometry, xcolor and hyperref. The script makes two passes and checks warnings, overflows and page counts. Output goes to `build/research/` and leaves the [review copies](../research/output/pdf/) intact.
