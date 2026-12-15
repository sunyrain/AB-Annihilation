# Reproducing the paper

[Paper](../AB-Annihilation.pdf) · [Overview](../README.md) · [简体中文](../README.zh-CN.md) · [Citation](../CITATION.cff)

The interval calculation bounds the three-dimensional small-contrast coefficient. Lean checks selected implications, including the comparison of coefficients from the stated inputs. The probabilistic limit and PDE arguments require separate review.

[Interval bounds and quadrature](reproduction.md) · [Literature screening](../calculations/literature/README.md)

## Run the checks

Run these commands at the repository root using Python 3.12 with assertions enabled. The first command uses only the standard library. The calculations use the pinned packages in a separate Python environment.

```sh
python verify.py
python -m pip install -r requirements.txt
python verify.py --full
```

For formal verification, install the toolchain and Mathlib cache described in the [Lean guide](../lean/README.md). Then run `python verify.py --lean`. The [recorded audit](../lean/checks.txt) covers 46 public theorems, including intermediate results.

### Additional check

```sh
python checks/reproduce.py --archive
```

Regenerate the two monthly catalog tables and check the stored RSS index offline. The alternative C++ quadrature requires Linux, FLINT, OpenMP and `bash checks/verify_all.sh`.

## Build and inspect

Run `python source/build.py` with pdfLaTeX available. It builds [the manuscript](../source/main.tex) in a temporary directory and saves `build/AB-Annihilation.pdf`. The archived paper stays at the repository root.

| Location | Contents |
| --- | --- |
| [source](../source/) | Main LaTeX source and typesetting tools |
| [calculations](../calculations/) | Calculation scripts and inputs |
| [checks](../checks/) | Reproduction records and packaging tools |
| [lean](../lean/) | Proofs, dependency pins and axiom audit |
| [docs](./) | Reading material and [illustrations](figures/) |
| [supplement](../supplement/) | Chinese reading guide |

[SHA256SUMS.txt](../SHA256SUMS.txt) covers the public files except the manifest itself. Maintainers can refresh it with `python checks/package.py --manifest-only` after reviewing and staging the intended files. Run `python checks/package.py` to create a local repository ZIP from that inventory.

## Other papers in this project

[Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange) · [Planar-LJ-Crystallization](https://github.com/sunyrain/Planar-LJ-Crystallization)
