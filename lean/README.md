# Lean verification of selected steps

[Paper](../AB-Annihilation.pdf) · [Reading guide](../supplement/AB-Annihilation-Guide.pdf) · [Axiom reports](checks.txt) · [Numerical checks](../docs/reproduction.md)

Thirteen files contain 106 public theorems. The proofs cover selected implications in the manuscript. For example, [`AB.Bounds.separation`](Bounds.lean#L152-L184) takes the projection inequality, quadrature error, moment bounds and other explicit hypotheses as inputs. It concludes that $5/32<0.1712<\kappa<0.199$. Lean does not run FLINT.

The [research notes](../research/README.md) have a separate audit. Run `python lean/check.py --research` to include them, or add `--fetch` when obtaining the cache. This uses the same axiom whitelist for both sets. The dated [verification record](../research/verification/README.md) reports the counts and scope.

## Run the checks

Use Lean and Lake v4.22.0 with Python 3.10 or newer. With elan on `PATH`, run this from the repository root.

```sh
python lean/check.py --fetch
```

The [toolchain file](lean-toolchain) selects Lean. The [Lake manifest](lake-manifest.json) fixes Mathlib at `79e94a093aff4a60fb1b1f92d9681e407124c2ca` and pins its dependencies. The first run needs Git and internet access. The `--fetch` option requests the imported Mathlib modules and their dependencies. Subsequent checks can omit it. To use an unpacked Lean distribution, add `--lean-bin` followed by the path to its `bin` directory.

[The checker](check.py) runs Lean on each source file with warnings as errors. It compares the reported theorem names with the public declarations in the file and fails on a missing, repeated or unexpected report. It accepts only `propext`, `Classical.choice` and `Quot.sound`. The expected last line is `Checked 106 public theorems in 13 files.`

To build the Lake library after fetching the dependencies, run `lake --wfail build` from this directory. Users with a matching prebuilt `LEAN_PATH` can run `AB_LEAN_ENV=path bash checks/verify_lean.sh` from the repository root.

## Where the proofs enter

| Module | Public theorems | Scope |
| --- | ---: | --- |
| [Contact](Contact.lean) | 5 | Weighted covering of free contacts, second moments and the algebra behind the deaths estimate (5) |
| [Order](Order.lean) | 4 | One-sided and minority bounds, plus the geometric iteration in (8)–(9) |
| [Direct](Direct.lean) | 11 | Absolute-value estimates near a sign change, energy and probability inequalities in §11 |
| [Encounters](Encounters.lean) | 10 | The two reaction fluxes, exceptional products and stacks, the high-dimensional exponent and the equal-rate critical comparison |
| [Response](Response.lean) | 8 | Finite differences at arbitrary order, stability on the sampled grid, division by the leading factor and the early cutoff in (R7) |
| [Locality](Locality.lean) | 11 | Strictness at zero covariance, finite weighted resampling, fourth-moment recurrence, energy bounds and the small-fluctuation comparison given its remainder |
| [Slice](Slice.lean) | 10 | Central binomial sums, the weighted conditional slice, projection losses, the fixed trial and the Gram estimate in Appendix B |
| [KernelAlgebra](KernelAlgebra.lean) | 6 | Polynomial identities and coefficient signs in Appendix C |
| [MixedHeat](MixedHeat.lean) | 2 | Mixed derivatives in the finite Gaussian calculation |
| [Ellipse](Ellipse.lean) | 3 | Lower estimates for the complex denominator under the stated ellipse bounds |
| [Bounds](Bounds.lean) | 14 | Conditional, truncation and quadrature bounds, coefficient separation and the Lee–Cardy remainder |
| [Remainder](Remainder.lean) | 6 | Support by a sign test, the response estimates, and the one-sided comparison for $0<|r|\le10^{-3}$ |
| [Entrance](Entrance.lean) | 16 | Energy identities, time splitting, absorption and arithmetic for [two conditional criteria](../research/README.md). All analytic inputs remain external. |

The stochastic construction, convergence of the fields, PDE comparison and Gaussian regression require separate mathematical arguments. The validity of the integral enclosures and the correspondence between the programs and the paper also remain outside this formalization.
