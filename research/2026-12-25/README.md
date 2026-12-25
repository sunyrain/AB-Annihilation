# The heat-potential spectrum and a wider contrast gap in two-species annihilation

**Jiangjie Qiu** · Department of Chemical Engineering, Tsinghua University · 25 December 2026

[Addendum PDF](AB-heat-potential-addendum.pdf) · [LaTeX source](AB-heat-potential-addendum.tex) · [Version 3 record](https://doi.org/10.5281/zenodo.25628189) · [Version 2 manuscript and calculations](https://doi.org/10.5281/zenodo.25314881)

This addendum is a preprint awaiting independent peer review. OpenAI Codex assisted with derivations, code, numerical checks and typesetting. The paper and accompanying materials are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## What changes

Let $T$ be the heat potential followed by a Laplacian, acting on Gaussian fields with the scaling of a white-noise charge. In dimensions $d=1,2,3$, on every positive Wiener chaos, $I+2T$ is unitarily equivalent to copies of a weighted shift with weights $\sqrt{(j+1)/(j+2-d/2)}$ for $j\ge0$. Thus the spectrum of $T$ is $|1+2\lambda|\le1$. Sections 3 and 4 give the proof, exact norms of all powers of $I+2T$, all complex affine combinations of $I,T$, and the resolvent outside that disk.

In dimension three, write $r=(D_A-D_B)/(D_A+D_B)$ and let $R$ be the balanced density amplitude divided by its value at equal diffusivities with the same arithmetic mean. The comparison is with the Lee–Cardy ratio $R_{\mathrm{LC}}$ as normalized in version 2, equation (48).

| Source | Interval | Strict lower bound on $(R-R_{\mathrm{LC}})/r^2$ |
| --- | --- | --- |
| Version 2, equation (56) | $0<\lvert r\rvert\le 1/1000$ | $1/500$ |
| [Research note of 20 December](https://github.com/sunyrain/AB-Annihilation/blob/afd8caa560e4490561cbdc5d93c7cb3f6918a8c1/research/Contrast-Gap.tex) | $0<\lvert r\rvert\le 1/100$ | $1/1000$ |
| This addendum, Theorem 1 | $0<\lvert r\rvert\le 1/100$ | $1/200$ |
| This addendum, Theorem 1 | $0<\lvert r\rvert\le 1/75$ | $1/1000$ |

The December 20 note already contains the three sharp real norms for $T$, $I+T$ and $T+I/2$, and the prescribed-sign comparison. The new proof uses spatial tangent subtraction, a density bound after exponential tilting, Gaussian derivative traces and an exact affine norm. The finite comparison concerns the amplitude itself. The sign at arbitrary contrast remains open.

## Assumptions and dependencies

- The particle model is the one in version 2, Theorem 1. Site pairs are i.i.d. and may be dependent within a pair. After any immediate cancellation the charge has mean zero and positive variance, and the total count has finite second moment. The diffusivities are positive. Opposite particles at the same site react at any fixed positive rate per pair or instantaneously.
- The amplitude application uses the particle limit and the normalized mild equation from version 2, especially (51). Equations (52)–(53) and Appendices A–C give the trial and the six inequalities displayed in (8) of this addendum. The operator results in Sections 2–4 are independent of these numerical inputs.
- The numerical checks use Arb interval arithmetic through Python–FLINT. They cover the finite integrals, inequalities and numerical error bounds described in the paper. The analytic proof and the particle limit require mathematical review.

## Reproduce the numerical checks

The directory is self-contained. No clone of the parent repository is required. Use Python 3.10 or later in an environment supported by Python–FLINT 0.9.0. Run from this directory with assertions enabled.

```sh
python -m pip install -r requirements.txt
python -B verify.py
```

The standard run regenerates the conditional integrals and the version 2 Hermite bounds through order 1024, checks the 128 reference rows and uses the supplied mixed sum. It then integrates the first 128 orders again for the new derivative estimates and checks both contrast intervals. It writes intermediate data to a temporary directory. The last line starts with `PASS` only after all requested checks succeed.

| Command | Scope |
| --- | --- |
| `python -B verify.py --new-only` | Take the six prior inequalities in (8) as inputs and verify the addendum, including a fresh integration of 128 Hermite orders. |
| `python -B verify.py --through 1024` | Run the standard checks and independently extend the new derivative sums to 1024 before the analytic tails. |
| `python -B verify.py --full --workers 1` | Also regenerate the mixed 232 by 232 Gauss–Legendre sum at 176-bit precision. Allow hours for this optional Python calculation. Increase the worker count if appropriate. |

The two rows below use the rounded upper bounds printed in Section 13. Each is a bound on a whole interval by monotonicity of the error estimates.

| Upper endpoint | Sum of five rounded costs divided by $r$ | Resulting lower estimate |
| --- | --- | --- |
| $1/100$ | 0.9261 | 0.0053805 |
| $1/75$ | 1.0122 | 0.0011388888… |

Both the standard derivative cutoff and the extended one were checked. The mixed sum was recomputed separately with the version 2 C++ implementation at the same order and precision. The bundled Python implementation was tested on selected nodes. The complete Python `--full` run was not repeated in preparing this addendum.

### Reference material

[verify.py](verify.py) is the main entry point. The files in [reference](reference) adapt the same author's version 2 calculations under CC BY 4.0, with relative input paths and simplified entry points.

- [slice.py](reference/slice.py) evaluates the conditional projection and the uncut trial.
- [tail.py](reference/tail.py) computes the Hermite enclosures and verifies the large-order bounds. [intervals.csv](reference/intervals.csv) contains the 128 low-order rows.
- [mixed.py](reference/mixed.py) verifies the ellipse bound, coefficient estimates, projection losses and tail bounds. [sum.txt](reference/sum.txt) gives the unshifted sum before multiplication by $2/\pi$. [quadrature.py](reference/quadrature.py) regenerates that sum.

## Rebuild the paper

A current LaTeX installation with pdfLaTeX and the packages listed in the preamble suffices. Run twice to resolve the cross-references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error AB-heat-potential-addendum.tex
pdflatex -interaction=nonstopmode -halt-on-error AB-heat-potential-addendum.tex
```
