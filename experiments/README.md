# Two-species annihilation

The inputs and results below are exploratory. Use a fresh working copy for reproduction. Some programs regenerate the archived tables in place. The [experiment requirements](requirements.txt) are separate from the [main checks](../docs/README.md).

## Check the stored tables without overwriting them

From the project root with Python 3.12, install `python -m pip install -r experiments/requirements.txt` and run `python verify.py --experiments`. The [replay program](replay.py) starts with no output tables in a temporary directory. It compares the set of files, row and column counts and nonnumeric fields exactly. Floating values use `math.isclose` with relative tolerance `1e-9` and absolute tolerance `1e-11`. Platform differences in optimization or random simulation can still matter. This check is separate from the proofs.

## Reproduce

Run from this directory with Python, NumPy, Numba and SciPy. The default run uses eight workers. A short smoke test with `--pilot` writes to a separate table.

```sh
python -B annihilation.py
python -B summarize.py
python -B check_rates.py
```

## Design

The continuous-time chain lives on a periodic lattice. An A or B particle jumps to each nearest neighbour at its own rate. A mixed pair annihilates immediately or at rate four. In the finite-rate chain a clock at four times a running upper bound on B occupancy is proposed for each A. Accepting with probability equal to local B occupancy divided by that bound gives the required pair hazard.

Each site independently holds k particles of A or k particles of B, each with probability 1/(2k), and is empty otherwise. Both means equal one half and the initial charge variance v equals k. No box is forced to have exactly equal totals. The estimated per-species density is the sample mean of (A+B)/(2 volume). The script checks charge conservation, particle counts and the occupation lists on small boxes. The two-site test conditions on one particle of each species, then compares simulated survival with an exponential or a two-state matrix exponential.

## Read the tables

* `boxes.csv` contains 488 independent boxes in 14 groups, with counts and seeds at powers of two. Groups 8 through 13 extend the initial time and size ranges using new seeds.
* `curves.csv` and `summary.csv` give time series and endpoints. The scaled amplitude is density times t^(d/4) divided by the square root of v. At equal rates the reference is (8πD)^(−d/4)/√(2π). Each effective exponent is log[ρ(t/16)/ρ(t)] / log(16).
* `contrasts.csv` lists ratios of the sample means. Each group has its own independent boxes. The reported 95 percent percentile intervals use 10,000 whole-box bootstrap draws, paired across time within each box. They quantify sampling noise only. The size comparison uses the same time and rates. No equality is assumed between equal and unequal diffusivities.
* `two_sites.csv` gives the independent survival benchmarks. The standardized residual for a rare event is a scale diagnostic only.

The target concerns infinite volume followed by large time. Finite boxes, the time window and global charge imbalance all affect the estimates. A finite-time comparison cannot decide the small-contrast coefficient in three dimensions.

## Use of large language models

OpenAI Codex prepared and ran these calculations, drafted the analysis and produced the figures. Independent review is pending.
