# Two-species annihilation verification record

20 December 2026 · [Manuscript baseline](https://github.com/sunyrain/AB-Annihilation/tree/2bafa9395398ac59062ea3e74133c8aa19ebfea8) · [中文审读](../Review.zh-CN.md) · [Research notes](../README.md)

## 20 December 2026

[Logarithmic freezing checks](logs/logfreeze-20261220.txt) test 9,120 identities in 80 heat polynomials, 38,880 lag comparisons, 1,024 fractional interpolation margins, 8,320 entropy splits, 6,324 annulus schedules and the physical threshold. Their [34 Lean statements](../LogarithmicFreezing.lean) cover the scalar calculations. The large-block estimate, change of measure and particle limits require review.

[Research drafts and reading route](../README.md) · [Rational checks](logs/entrance-20261220.txt)

The proposed range is $1\le d_f/d_s\le2$ for every finite $\sigma_s>0$. Run these exact checks from the root.

~~~sh
python -B research/check_deficit.py
python -B research/check_uniform.py
python -B research/check_signed.py
python -B research/check_relative.py
python -B research/check_wider.py
python -B research/check_strong.py
~~~

They check the inverse-moment and quotient constants, the uniform spectral argument's scalar inequalities and the final signed time split. All decisions use rational comparisons. Printed decimal bounds are rounded. The all-contrast check also tests 3,366 heat weights, 65,536 four-field samples and 512 discrete energy cases. The wider contrast check tests the retained mass estimate, spectral and quotient constants and squared time operator. The large-variance check covers the minority estimate, scalar adjoint constants, time primitive spectrum and contraction. The six companion Lean files contain 21, 10, 19, 17, 19 and 14 statements. The unified audit also includes the 22 curvature lemmas, 30 statements for localized potentials and large strengths, 20 interface lemmas and 36 on response and derivatives, 24 for equal-rate strength dependence, 19 for dimensions below four, 25 for the comparison in three dimensions, 35 for the interval through $7/4$, 27 on the moving zero, 40 on the quartic expansion, 25 on phase fractions, 22 for the slow endpoint, 25 for immobile traps, 26 for the capacity limit, 24 for critical geometry, 30 for the contact transition, 34 for the critical threshold, 33 for hitting capacity, 24 for the explicit exponent, 33 for the contact gauge, 20 for the occupation formula, 49 for contact lifetimes, 51 for the interval through two, 58 for large ratios, 71 for slow transfer, 40 for the measure limit, 25 for the freezing law, 24 for the entrance construction, 34 for logarithmic freezing, 23 for Palm observations, 27 for the unfrozen measure, 26 for typical times, 37 for uniform energy, 34 for deterministic times, the earlier seven and the original 106, for 1286 statements in 56 files. Use `python -B verify.py --lean` with the pinned imports. The remaining work for reviewers includes the trace and common-noise inputs, the weak Gaussian derivative, the adjoint estimate and the moment iteration.

### Large diffusivity ratios

Run `python -B research/check_entry.py` for the [mean, coupling and covariance checks](logs/entry-20261220.txt). The [24 declarations](../StationaryEntrance.lean) include scalar induction steps and finite identities. Compactness in the original noise and identification of the limiting response require analytic review.

Run `python -B research/check_freeze.py` for the [entropy and recurrence checks](logs/freeze-20261220.txt). The [25 declarations](../FreezingLaw.lean) cover finite parts of the pressure and derivative bounds. The frozen equation, random tests and transfer to the survival law require independent review.

Run `python -B research/check_chaos.py` for the [negative norm and covariance checks](logs/chaos-20261220.txt). The [40 declarations](../ChaosLimit.lean) cover exponent balances, identities and implications. The coupled stochastic comparison, dimension and passage to powers are analytic steps.

Run `python -B research/check_slow.py` for [kernel and tilt checks](logs/slow-20261220.txt). The [71 declarations](../SlowTransfer.lean) cover scalar implications of the transfer estimates. The switching derivative, relative localization and survival arguments require mathematical review.

Run `python -B research/check_fast.py` for the [heat response checks](logs/fast-20261220.txt), including 112 ratios at 224 bits. The [58 declarations](../FastRegime.lean) cover algebraic identities and scalar estimates. The Brownian path estimate, localization and passage to the entrance require independent mathematical review.

### Diffusivity ratio two

Run `python -B research/check_doubling.py` for the [160-bit bounds](logs/doubling-20261220.txt) on 36,000 Gaussian cells, 52,002 quadratics and 4,096 heat integration cells. The [51 declarations](../DoublingContrast.lean) check algebra and implications. The Gaussian support estimate and comparison using a positive solution of the time equation need analytic review.

### The explicit contact exponent and hitting probabilities

Run `python -B research/check_lifetime.py` for the [lifetime tests](logs/lifetime-20261220.txt), including 56,240 signed suffixes, 21,465 mixed-height factors and 6,534 barrier tests. The [49 declarations](../ContactLifetimes.lean) address scalar identities and implications. The change of Gaussian variables and disintegration of the marked measure require separate review.

Run `python -B research/check_content.py` for [contact transform and comparison tests](logs/content-20261220.txt). The [20 declarations](../ContactContent.lean) include the limiting squeeze with the two shifted estimates as hypotheses. The comparison of random measures remains an analytic argument.

Run `python -B research/check_gauge.py` for [occupation, resampling, gauge and time tests](logs/gauge-20261220.txt). The [33 declarations](../ContactGauge.lean) cover the scalar arguments. The stochastic measure and conditional resampling estimates require separate review.

Run `python -B research/check_exponent.py` for [mesh and transform tests and a 224-bit enclosure of the transition](logs/exponent-20261220.txt). Its [24 declarations](../ExactExponent.lean) include a limit theorem conditional on both probability comparisons and the elliptic exponent. The other checks use 88 coordinates in rescaled gradients, 171 Fourier or inverse matrix tests, 16 displaced Gaussian integrals and 790 examples of the exponent bounds.

Run `python -B research/check_hitting.py` for the [event and flow tests](logs/hitting-20261220.txt), including 980 cluster comparisons, 890 flow nodes and 12,761 pairs of labels. Its [33 declarations](../HittingCapacity.lean) cover selected finite implications. Neither file establishes the field construction or random-set arguments.

### Contact and negative moments

Run `python -B research/check_threshold.py` for [nested events, projected signs, geometry and the cylinder calculation](logs/threshold-20261220.txt). These include 1,092 path tests, 53,133 neighbor checks and 6,241 tests of the tilted remainder. The [34 declarations](../CriticalThreshold.lean) verify finite scalar arguments. They do not establish the white-noise estimates, dimension or extinction claims.

### Contact transition at positive intensity

Run `python -B research/check_transition.py` for the [finite projection and branching tests](logs/transition-20261220.txt). These include 279 conditional independence cases, 602 truncations if the parent check is removed, 15 offspring tests, 12,324 scale comparisons and 2,033 Gaussian translations. The [30 declarations](../ContactTransition.lean) check algebraic implications. The Gaussian field construction, the independence assertion for the recursion and the limiting dimension estimate require mathematical review.

### Geometry at the critical tail

Run `python -B research/check_geometry.py` for [tree counts and the integrated covariance](logs/geometry-20261220.txt). The tests cover 96 weighted trees, 80 frequency bounds, 2,397 scalar minima and a 192-bit computation of a sufficient threshold. The [24 declarations](../CriticalGeometry.lean) verify selected finite statements. Gaussian chaining, passage from the weighted trees to random sets and uniqueness of the distributional solution require mathematical review.

### Three-dimensional trap capacity

Run `python -B research/check_capacity.py` for [rational tests](logs/capacity-20261220.txt). They include 4,941 source and amplitude cases, 20,736 Green function identities, 55,296 contact bounds and 3,750 policies interrupted by marks. The [26 declarations](../CapacityLimit.lean) cover selected inequalities. The rare-mark limit, random environments and the convergence of the empirical measures are analytic arguments.

### Immobile traps on the lattice

Run `python -B research/check_immobile.py` for [rational tests](logs/immobile-20261220.txt). They include 7,936 quantile cuts with possible ties, 3,240 reflected steps and 1,920 marked walk comparisons over 12 laws. The [25 declarations](../ImmobileTraps.lean) cover selected relations for the stopping and tail arguments. The martingale estimates, convergence in law and independence at the first marked visit need separate review.

### Slow diffusivity tending to zero

Run `python -B research/check_slow_endpoint.py` for the [finite checks](logs/slow_endpoint-20261220.txt). These cover Gaussian scales, heat kernel ratios, 13,376 sample terminal clocks and 1,944 discrete obstacle slices. The [22 declarations](../SlowEndpoint.lean) verify clock inequalities, exponent relations and implications of algebraic identities. The continuum limit, energy comparison, Gaussian perturbation and random-set arguments require independent review.

### Phase fractions and the distribution function

Run `python -B research/check_phase.py` for [192-bit scalar checks](logs/phase-20261220.txt), including the normal comparison, the 128-row Hermite table and the cubic coefficient in an averaging example. The [25 declarations](../PhaseFraction.lean) check finite algebra. The Gaussian rearrangement, the two-coordinate conditional layer and the uniform cutoff estimates remain analytic steps.

### Quartic expansion and slope

Run `python -B research/check_quartic.py` for [paired cancellations, two-variable profiles and finite Gaussian examples](logs/quartic-20261220.txt). The [40 declarations](../QuarticResponse.lean) cover selected algebra, including the cancellation before taking limits. The two-point integration, level-set differentiation and the uniformity across cutoffs are analytic requirements.

### The moving zero

Run `python -B research/check_layer.py` for the [conditional gradient and sign tests](logs/layer-20261220.txt). The [27 statements](../LayerCancellation.lean) cover algebra including the inverse-moment split and the moving threshold. The joint localization in Sections 11–14 and the pathwise heat integral in Section 7 are analytic steps.

### Four-dimensional interval through seven quarters

Run `python -B research/check_sharper.py` for the [160-bit checks](logs/sharper-20261220.txt). They put the stopped fraction below 0.123 and the squared feedback below 0.973. See [35 statements](../SharperContrast.lean) for the algebra including the comparison function on both sides of the join. The conversion of subpopulation mass into a volume estimate and the dyadic spectral summation in particular require analytic review.

### Three-dimensional comparison

The [160-bit interval checks](logs/contrast-20261220.txt) reuse the 128-row table from the manuscript. Run `python -B research/check_contrast.py`. They verify the clipping loss, weighted projections, crossing estimates and rounded scalar margin of 0.00152. The [25 statements](../ContrastGap.lean) check scalar implications. Review the positive comparison in §§3–3.1, the lower boundary at zero heat time in §7.1 and the Hermite trace in §10 separately.

### Response below dimension four

The [subcritical checks](logs/subcritical-20261220.txt) cover 21 exponent tests, 16,524 finite shifts, 68,520 transitions of two adapted clocks and the local slope gap. Run `python -B research/check_subcritical.py`. The [19 scalar implications](../SubcriticalResponse.lean) leave the transition bounds, Gaussian shifts and optimal stopping comparison for independent review. No sign at the endpoint is inferred from the discrete tests.

### Strength dependence at equal diffusivities

The [Stieltjes check](logs/stieltjes-20261220.txt) covers 3,125 rational substitutions, the denominator Bernstein coefficients, 64 tree orders, 195 transformed coefficients and 252 variational brackets on finite test measures. It uses Python–FLINT at 104 bits for five product rules at order 36. Sections 10–12 of the [draft](../output/pdf/Stieltjes-Strength.pdf) give the error analysis. Run `python -B research/check_stieltjes.py`. The [24 scalar statements](../StieltjesStrength.lean) do not establish the representation theorem, the entrance comparison or the passage from the Gaussian field to the finite integrals.

### Amplitude and field derivatives

The [derivative check](logs/amplitude-20261220.txt) compares 107,163 secant changes, 3,969 flux differences, 1,024 first and second derivative pairs and 72 increments. It interpolates from seven rational nodes for 256 discrete recursions whose signs stay fixed. The [18 Lean statements](../AmplitudeResponse.lean) include the scalar tangent equation and the two-sided slope estimate. The discrete tests do not cover the continuum sign changes, uniform small-charge estimate or stochastic differentiability.

### Response to forcing on one time interval

The [response check](logs/pulse-20261220.txt) tests 4,185 choices of exponents, 6,480 heat response variances and 1,088 geometric sums. The [Lean module](../PulseResponse.lean) checks 18 scalar implications. The argument giving a strictly positive decay exponent in [the draft](../output/pdf/Pulse-Response.pdf) uses compactness. The examples give no general numerical lower bound on this exponent.

### Interface at equal rates

The [ball-arithmetic log](logs/interface-20261220.txt) records four integrals, the two normalized amplitude coefficients and the root mean square coefficient. Run `python -B research/check_interface.py`. See Sections 10–10.1 of the [interface draft](../output/pdf/Equal-Interface.pdf) for the tail and Taylor bounds. The [20 Lean statements](../EqualInterface.lean) cover algebraic parts of the expansion and of the positive second coefficient. Neither check derives the stochastic expansion.

### All finite ratios at sufficiently large strength

The [finite checks](logs/potentials-20261220.txt) cover 823 choices of scale exponents, 14,814 Gaussian barrier tests, 17,015 interval projections and 72 discrete product identities. A separate calculation checks the signs of the reaction for 14,641 pairs of environments, 10,000 discrete diffusion inequalities and 114,244 changes of the absolute-value secant. Run `python -B research/check_potentials.py` and `python -B research/check_strength.py` from the root. The weak-solution averaging, independence estimates and compactness argument are analytic. These finite tests give no numerical value of the strength threshold.

### Strong-noise curvature

The [interval log](logs/curvature-20261220.txt) uses the [three C++ tensor sums](../curvature/sum.txt). The verification checks the finite moments, conditional trial, sign matrix, ellipse bounds and the scalar implication for $0.2509<\kappa_4<0.2742$. In the large-variance limit the proposed normalized amplitude exceeds the one-step Gaussian ratio by more than $r^2/5000$ for $0<|r|\le10^{-6}$. Run `python -B research/check_curvature.py` with the pinned Python requirements, or [recompute the tensor rules](../../docs/reproduction.md#strong-noise-curvature-in-dimension-four) first. The analytic steps include taking a finite adjoint cutoff before the mixed pairing, controlling rare sign changes and proving the limiting equation used in the comparison.

## 18 December 2026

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
