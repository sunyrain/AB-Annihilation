# Reproducing the paper

**Version 3.** The proof of the wider interval in Theorem 14 and its numerical checks are in the [separate addendum](../research/2026-12-25/README.md). Run its local verification program from that directory. The root verifier checks file integrity for these additions. The earlier formal checks do not cover the new results.

[Paper](../AB-Annihilation.pdf) · [Overview](../README.md) · [Citation](../CITATION.cff)

The interval calculation bounds the three-dimensional small-contrast coefficient. Lean checks selected implications, including the comparison of coefficients from the stated inputs. The probabilistic limit and PDE arguments require separate review.

[Interval bounds and quadrature](reproduction.md) · [Literature screening](../calculations/literature/README.md)

## Run the checks

Run these commands at the repository root using Python 3.12 with assertions enabled. The first command uses only the standard library. The calculations use the pinned packages in a separate Python environment.

```sh
python verify.py
python -m pip install -r requirements.txt
python verify.py --full
```

For formal verification, install the toolchain and Mathlib cache described in the [Lean guide](../lean/README.md). Then run `python verify.py --lean`. The [recorded audit](../lean/checks.txt) covers 106 public theorems, including intermediate results.

### Additional check

```sh
python checks/reproduce.py --archive
```

Regenerate the two monthly catalog tables and check the stored RSS index offline. The C++ quadrature uses OpenMP on Linux and C++17 threads on Windows x64. See [platform instructions](reproduction.md).

## Build and inspect

Run `python source/build.py` with pdfLaTeX available. It builds [the manuscript](../source/main.tex) in a temporary directory and saves `build/AB-Annihilation.pdf`. The archived paper stays at the repository root.

| Location | Contents |
| --- | --- |
| [source](../source/) | Main LaTeX source and typesetting tools |
| [calculations](../calculations/) | Calculation scripts and inputs |
| [checks](../checks/) | Reproduction records and packaging tools |
| [lean](../lean/) | Proofs, dependency pins and axiom audit |
| [docs](./) | Reading material and [illustrations](figures/) |
| [supplement](../supplement/) | Reading guide |

[SHA256SUMS.txt](../SHA256SUMS.txt) covers the public files except the manifest itself. Maintainers can refresh it with `python checks/package.py --manifest-only` after reviewing and staging the intended files. Run `python checks/package.py` to create a local repository ZIP from that inventory.

## Additional checks in the 17 December snapshot

The standard-library [time-split check](../research/check_entrance.py) evaluates both thresholds by exact rational arithmetic. The covariance and reaction conditions are mathematical inputs.

The [review draft](../research/Entrance-Energies.pdf) and [standalone source](../research/Entrance-Energies.tex) are separate from the main PDF. To typeset the note in a working copy, run `pdflatex -no-shell-escape -halt-on-error Entrance-Energies.tex` twice from `research/`.

The [experiment directory](../experiments/README.md) has a separate [environment](../experiments/requirements.txt). The standard verification command checks the stored files by hash. Run `python verify.py --experiments` from the repository root to recompute the exploratory tables in temporary storage. Direct simulation commands can write new tables in place.

## Other papers in this project

[Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange) · [Planar-LJ-Crystallization](https://github.com/sunyrain/Planar-LJ-Crystallization)
