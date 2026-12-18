# Two-species annihilation verification record

18 December 2026 · [Manuscript baseline](https://github.com/sunyrain/AB-Annihilation/tree/2bafa9395398ac59062ea3e74133c8aa19ebfea8) · [中文审读](../Review.zh-CN.md) · [Research notes](../README.md)

The three-dimensional contrast calculation and the proposed four-dimensional uniqueness criterion have separate inputs.

| Evidence | What was checked |
|---|---|
| [Interval calculations](logs/full.txt) | The 232 by 232 quadrature, the projection and tail estimates, $0.1712<\kappa<0.199$ and the one-sided comparison for $0<\lvert r\rvert\le10^{-3}$. This run includes the first six pages of the new note. |
| [Final scalar checks](logs/quantitative.txt) | The time splits, 2,401 reaction samples, kernel and moment constants, and a contraction factor below 0.90 for the proposed parameter range. |
| [Original Lean audit](logs/lean.txt) and [final supplement](logs/research-lean.txt) | 106 public theorems in 13 original files. The seven supplemental lemmas include the four in the earlier log. |
| [Particle experiment](logs/experiments.txt) | All five tables matched, including 488 periodic boxes in 14 groups. This run began before the draft was added. |

The final revision added the explicit range $d_f/d_s\le2$ and $k_*\sqrt v/d_s\le10^{-6}$. Its Python and Lean checks were repeated separately. The three-dimensional integration code and its inputs did not change. The common-noise construction, kernel bounds and the argument controlling both species throughout a cylinder remain analytic inputs. General four-dimensional uniqueness is open.

## Check the constants

~~~sh
python -B research/check_bands.py
~~~

This calculation uses the standard library. The full interval calculation requires python-flint from the root requirements.

## Reproduction scope

Run the commands from the repository root. See the [reproduction guide](../../docs/README.md) and [Lean setup](../../lean/README.md) for prerequisites. `python -B verify.py` checks the current SHA-256 manifest. `python -B verify.py --full` runs the finite checks. `python -B verify.py --lean` runs the original audit and supplemental lemmas. The separate `python -B verify.py --experiments` command uses the [experiment dependencies](../../experiments/requirements.txt).

The recorded runs used Python 3.12.16 on macOS arm64 and Lean 4.22.0 with the pinned Mathlib revision. Logs reflect the files present during each run, before this record was added. Local paths and whitespace have been normalized. These checks cover the stated calculations and formal implications. The research drafts await independent mathematical review.
