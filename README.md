# Density asymptotics for two-species annihilation with unequal diffusivities

**Jiangjie Qiu** · Department of Chemical Engineering, Tsinghua University<br>
Research manuscript · 15 December 2026 · No independent peer review claimed

[Paper · 24 pages](AB_Density_Amplitude.pdf) · [简体中文](README.zh-CN.md) · [中文导读 · 3 页](AB_Review_CN.pdf) · [LaTeX](source/AB_Density_Amplitude.tex) · [Reproduce](#reproduce-the-bounds) · [Lean proofs](lean/README.md) · [Cite](CITATION.cff)

**Each reaction removes two particles. What determines how many remain?**

Start with six A particles and four B particles in a box. After two pairs annihilate, the excess of A over B is still two. A single jump out of the box can change that excess.

![Six A and four B become four A and two B. The excess stays at two until one A leaves the box.](docs/figures/counts.svg)

The picture tracks counts. Particles move independently on the integer lattice. Each type jumps to each nearest neighbour at its own positive rate $D_A$ or $D_B$. Opposite particles at the same site annihilate in pairs, either immediately or at a fixed rate $\lambda>0$ per pair. There is no external input.

## In three dimensions, what remains after 16 times as long?

Consider the box a particle can explore on the diffusion scale. Its side grows like $\sqrt t$. For independent, balanced initial counts across sites, the typical initial imbalance grows like the square root of the volume.

| At time $16t$ compared with $t$ | Relative scale in three dimensions |
| --- | ---: |
| Side of the box | $4$ |
| Number of sites | $64$ |
| Standard deviation of the initial excess | $8$ |
| Initial excess per site, measured by its standard deviation | $1/8$ |

This calculation suggests an exponent. It leaves open how much excess crosses the boundary and how many opposite particles coexist inside. [Section 2](source/AB_Density_Amplitude.tex#L96-L221) controls transport fluctuations by deleting a starting site. It then uses the duration of potential encounters to bound how many distinct particles die.

[Theorem 1](source/AB_Density_Amplitude.tex#L55-L75) gives a limit for the mean density **of either species**, $\rho(t)=\mathbb E A_t(0)=\mathbb E B_t(0)$.

```math
\lim_{t\to\infty}t^{d/4}\rho(t)=\sqrt{v}\,c_d(D_A,D_B),\qquad d=1,2,3.
```

Thus $\rho(16t)/\rho(t)\to 1/8$ in three dimensions. Both reaction rules give the same leading amplitude. The total density is $2\rho(t)$. At equal rates, $c_d(D,D)=(8\pi D)^{-d/4}/\sqrt{2\pi}$.

The initial count pairs are i.i.d. across sites. The two counts at one site may be dependent. Their difference has mean zero and variance $0<v<\infty$. For finite reaction rates the sum must also have finite second moment. Immediate annihilation starts by cancelling pairs at time zero.

## How much does unequal diffusion change the amplitude?

In three dimensions, hold the mean diffusivity $\bar D=(D_A+D_B)/2$ fixed and write $r=(D_A-D_B)/(D_A+D_B)$. Exchanging the species leaves the density unchanged. [Theorem 6](source/AB_Density_Amplitude.tex#L473-L511) identifies the first correction to the equal-rate amplitude.

```math
R(r)=\frac{c_3(D_A,D_B)}{c_3(\bar D,\bar D)}
    =1+\kappa r^2+O(|r|^{5/2}).
```

![Lee–Cardy gives 0.15625. The certified open lower bound for the quadratic coefficient is 0.1595.](docs/figures/coefficient.svg)

The manuscript bounds $\kappa$ from below. The gap between coefficients exceeds $0.00325$. To compare the **amplitudes**, one must also control the remainder. The explicit estimate gives $R(r)-R_{\mathrm{LC}}(r)>r^2/500$ for $0<|r|\le 10^{-18}$. This interval is sufficient. The sign at arbitrary contrast remains open.

## Reading the proof

| Question | Paper | Main step |
| --- | --- | --- |
| How fast does density decay in any dimension? | [§2](source/AB_Density_Amplitude.tex#L96-L221), pp. 2–6 | Two-sided order $(1+t)^{-\min(d/4,1)}$ |
| What fixes the leading constant below dimension four? | [§§3–4](source/AB_Density_Amplitude.tex#L222-L439), pp. 6–12 | A two-phase diffusion from spatial white noise and the expectation formula (22) |
| How long does the minority persist near balance? | [§5](source/AB_Density_Amplitude.tex#L440-L472), p. 12 | For one initial particle per site with small bias $\delta$ toward B, the integrated A density grows as $K_3\delta^{-1/3}$ in three dimensions |
| Where does the second-order correction come from? | [§§6–7](source/AB_Density_Amplitude.tex#L473-L642), pp. 12–16 | The first response and a contribution from changes of sign |
| Why is the coefficient strictly larger? | [Appendices A–C](source/AB_Density_Amplitude.tex#L644-L985), pp. 17–23 | A conditional projection, Hermite tails and finite quadrature |

The density, process and occupation-time results use no numerical input. The interval calculations enter the strict coefficient comparison. [Eight Lean files](lean/README.md) verify selected mathematical steps under explicit hypotheses. The [literature screen](literature/README.md) records the coverage and gaps of a separate search. It cannot establish priority.

## Reproduce the bounds

Run from the repository root with Python 3.10 or newer and assertions enabled. The reference Python run used 3.12.

```sh
python verify.py --archive
python -m pip install -r requirements.txt
python verify.py
python verify.py --full
```

| Command | Scope |
| --- | --- |
| `python verify.py --archive` | Check [SHA-256](SHA256SUMS) and the saved literature indices offline, using only the standard library |
| `python verify.py` | Recheck the final comparison from the stored moments and quadrature |
| `python verify.py --full` | Recompute all three appendices in temporary storage, compare 96 moment rows and the quadrature with the [reference run](docs/verification-python.txt), then verify the new bounds |
| `bash verify_all.sh` | Full check with the original C++17/OpenMP quadrature on Linux. See the [Linux log](verification.txt) |
| `python lean/check.py --fetch` | With Lean 4.22.0 and Lake, fetch Mathlib dependencies and check [46 public theorems](lean_verification.txt) |

[Verification details and PDF builds](docs/reproduction.md) · [Manual GitHub Actions workflow](.github/workflows/verify.yml) · [Figure source](docs/figures.py)

## Use of large language models (LLMs)

OpenAI Codex assisted with typesetting, bilingual documentation, figures, the portable Python quadrature, Lean axiom checks, verification runs and deposit metadata. The scope of the checks is described in the [reproduction guide](docs/reproduction.md).

## Citation and license

Jiangjie Qiu. *Density asymptotics for two-species annihilation with unequal diffusivities*. Research manuscript, 15 December 2026. Please include the commit when citing a particular calculation or proof. [Citation metadata](CITATION.cff)

© 2026 Jiangjie Qiu. The manuscript and all original material in this repository, including the code, figures and Lean proofs, are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Full license](LICENSE). Third-party material, including bibliographic records and external dependencies, retains its own terms.
