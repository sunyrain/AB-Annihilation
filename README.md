# Density asymptotics for two-species annihilation with unequal diffusivities

**Jiangjie Qiu**<br>
Department of Chemical Engineering, Tsinghua University · 16 December 2026 · Awaiting independent peer review

[Paper · 59 pages](AB-Annihilation.pdf) · [LaTeX](source/main.tex) · [Reproduce](docs/README.md) · [Lean proofs](lean/README.md) · [Cite](CITATION.cff) · [Reading guide](supplement/AB-Annihilation-Guide.pdf) · [Zenodo series](https://doi.org/10.5281/zenodo.25236620)

[Research notes](research/README.md) · [Experiments](experiments/README.md) · [Verification scope](docs/README.md) · [中文审读](research/Review.zh-CN.md) · [Verification record](research/verification/README.md)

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

This calculation suggests an exponent. It leaves open how much excess crosses the boundary and how many opposite particles coexist inside. [Section 2](source/main.tex#L112-L237) controls transport fluctuations by deleting a starting site. It then uses the duration of potential encounters to bound how many distinct particles die.

[Theorem 1](source/main.tex#L59-L81) gives a limit for the mean density **of either species**, $\rho(t)=\mathbb E A_t(0)=\mathbb E B_t(0)$.

```math
\lim_{t\to\infty}t^{d/4}\rho(t)=\sqrt{v}\,c_d(D_A,D_B),\qquad d=1,2,3.
```

Thus $\rho(16t)/\rho(t)\to 1/8$ in three dimensions. Both reaction rules give the same leading amplitude. The total density is $2\rho(t)$. At equal rates, $c_d(D,D)=(8\pi D)^{-d/4}/\sqrt{2\pi}$.

The initial count pairs are i.i.d. across sites. The two counts at one site may be dependent. Their difference has mean zero and variance $0<v<\infty$. For finite reaction rates the sum must also have finite second moment. Immediate annihilation starts by cancelling pairs at time zero.

## What changes at dimension four?

Let $Z$ be the relative walk of one A and one B, with jump rate $D_A+D_B$ to each neighbour. Define

$$
\tau_*=\lambda^{-1}+\int_0^\infty \mathbb P_0(Z_s=0)\,ds,\qquad k_*=\tau_*^{-1},
$$

using $\lambda^{-1}=0$ for instantaneous annihilation. These constants enter the results in dimensions four and above.

- **Above four**, [Theorem 6](source/encounters.tex) gives $\rho(t)=\tau_*/t+O(t^{-1-(d-4)/(d+2)})$. An isolated pair fixes the leading constant. The proof controls the loss to a third particle, including jumps into a stack.
- **In four dimensions**, [Theorem 7](source/critical.tex) identifies the local reaction term $k_*ab$ in every subsequential limit. [Theorem 9](source/influence.tex) shows that each limiting pair is a function of the initial charge and proves $\liminf_{t\to\infty}t\rho(t)>\tau_*$ for every pair of positive diffusivities. The open question is whether different subsequences can yield different functions in general.

### When do we have a unique four-dimensional limit?

Write $D=(D_A+D_B)/2$, $r=(D_A-D_B)/(2D)$ and $\sigma=k_*\sqrt v/D$. In the following regimes $t\rho(t)$ converges to $c_4(v,D_A,D_B,\lambda)$, independent of the initial law beyond the charge variance. Both smallness thresholds are qualitative.

| Regime | Result |
| --- | --- |
| $D_A=D_B=D$ | [Theorem 7](source/critical.tex) gives $\tau_*<c_4\le\tau_*+k_*v/[4(8\pi D)^2]$. |
| Sufficiently small $\lvert r\rvert$ at fixed $v,D,\lambda$ | [Theorem 10](source/uniqueness.tex) compares two candidate limits using the same initial noise. [Theorem 8](source/response.tex) gives an expansion through every finite even order in $r$. |
| Sufficiently small $\sigma$ on any fixed $\lvert r\rvert\le r_1<1$ | [Theorem 11](source/weak.tex) gives a second expansion through every finite even order in $\sigma$. At fixed $D,v,\lambda$ the density constant is strictly larger for every nonzero contrast in this range than at equality. |

The first correction for small charge fluctuations is explicit.

$$
k_*c_4=1+\frac{\sigma^2}{4(8\pi)^2}\Phi(r)+O_{r_1}(\sigma^4),
\qquad \Phi(r)=\sum_{j=0}^{\infty}\frac{2r^{2j}}{(j+1)(j+2)}.
$$

The error after subtracting the equal-rate value improves to $O_{r_1}(\sigma^4 r^2)$, so the comparison also holds as the rates approach each other.

[Section 7.9](source/pairs.tex) gives the pair profile uniformly in the lattice separation. In the balanced uniqueness regimes, the mean reaction intensity $j(t)$ satisfies $t^2j(t)\to c_4$. At separations $|z|=o(\sqrt t)$ the mean number of A–B pairs with endpoints $0,z$ satisfies $t^2\mathbb E[A_t(0)B_t(z)]=\tau_*c_4H(z)+o(1)$, where $H(z)$ is the survival probability of an isolated pair.

[Theorems 12 and 13](source/consequences.tex) treat a small initial bias and the particle process at the spacing between survivors. In dimension four outside the uniqueness regimes, the local result holds along each converging macroscopic subsequence.

## How much does unequal diffusion change the three-dimensional amplitude?

In three dimensions, hold the mean diffusivity $\bar D=(D_A+D_B)/2$ fixed and write $r=(D_A-D_B)/(D_A+D_B)$. The limiting amplitude is symmetric under exchanging the species. [Theorem 14](source/main.tex#L500-L538) identifies the first correction to the equal-rate amplitude.

```math
R(r)=\frac{c_3(D_A,D_B)}{c_3(\bar D,\bar D)}
    =1+\kappa r^2+O(|r|^{5/2}).
```

![The Lee–Cardy value 0.15625 and the certified interval from 0.1712 to 0.199, with both endpoints excluded.](docs/figures/coefficient.svg)

The certified interval **$0.1712<\kappa<0.199$** puts the coefficient more than $0.01495$ above $5/32$. To compare the amplitudes at nonzero contrast, [Section 11.5](source/contrast.tex) controls the remainder separately and gives

$$
 R(r)-R_{\mathrm{LC}}(r)>r^2/500\qquad(0<|r|\le 10^{-3}).
$$

The comparison at arbitrary contrast remains open.

## Reading the proof

| Question | Paper | Main step |
| --- | --- | --- |
| How fast does density decay in any dimension? | [§2](source/main.tex#L112-L237) | Two-sided order $(1+t)^{-\min(d/4,1)}$ |
| What fixes the leading constant below dimension four? | [§§3–4](source/main.tex#L238-L457) | A two-phase diffusion from spatial white noise and the expectation formula (22) |
| How long does the minority persist near balance? | [§5](source/main.tex#L458-L490), [§8](source/consequences.tex#L1-L44) | Power laws below four, logarithmic growth from dimension four, and a finite correction above four |
| How do repeated meetings affect the reaction rate? | [§6](source/encounters.tex), [§7](source/critical.tex) | The relative Green function, pair survival and the critical quadratic system |
| How is the critical expansion obtained? | [§7.5](source/response.tex) | A common noise coupling and finite differences in the diffusivities |
| What distinguishes measurability from uniqueness in dimension four? | [§7.6](source/influence.tex), [§7.7](source/uniqueness.tex), [§7.8](source/weak.tex) | A switching diffusion, estimates for resampling distant noise and an explicit linear kernel |
| What happens at the typical spacing between particles? | [§9](source/consequences.tex#L45) | Conditional Poisson clouds followed over local time windows |
| How do sign changes affect the three-dimensional coefficient? | [§§10–11](source/main.tex#L500-L658), [one-sided bound](source/contrast.tex) | A conditional second moment and a mixed heat integral |
| How are the constants certified? | [Appendices A–C](source/main.tex#L680-L1121) | Gaussian projections, Hermite tails and finite quadrature |

The density limits, critical expansion and occupation-time results use no numerical input. The interval calculations enter the three-dimensional coefficient and the explicit nonzero-contrast comparison. [Thirteen Lean modules](lean/README.md) verify selected implications under explicit hypotheses. The [literature screen](calculations/literature/README.md) records the coverage and gaps of a separate search. It cannot establish priority. See also the [1991 summary by Bramson and Lebowitz](https://doi.org/10.1007/BF01049591) for earlier equal-rate results.

## Critical entrance energies

The [time-split estimate](research/Entrance-Energies.pdf) uses the recent part of a heat potential to absorb a square loss. For $p=4/3$, $b=0$ and $\delta\le d_s$ it gives a sufficient test $K\delta^2/(\pi^2 d_s^3)<3456$. The required covariance and reaction bounds remain hypotheses. The small-contrast and small-fluctuation regimes in the main manuscript are unchanged. The [finite-box simulations](experiments/README.md) probe sensitivity to the rates and box size.

The [new critical-dimension draft](research/Critical-Bands.pdf) proposes an explicit sufficient range for uniqueness, $d_f/d_s\le 2$ and $k_*\sqrt v/d_s\le 10^{-6}$, where $d_s$ is the slower diffusivity. It quantifies part of the qualitative small-fluctuation argument and relies on the manuscript's common-noise and derivative results. Independent review is pending. Arbitrary-parameter uniqueness remains open.

The [research notes](research/README.md) are separate drafts for review. Run `python verify.py --full` for the finite checks and `python verify.py --lean` for the Lean checks, including the supplementary lemmas.

## Reproduce the bounds

Run from the repository root with Python 3.10 or newer and assertions enabled. The reference Python run used 3.12.

```sh
python verify.py
python checks/reproduce.py --archive
python -m pip install -r requirements.txt
python checks/reproduce.py
python verify.py --full
```

| Command | Scope |
| --- | --- |
| `python verify.py` | Check [SHA-256](SHA256SUMS.txt) with the standard library |
| `python checks/reproduce.py --archive` | Verify the local literature indices offline |
| `python checks/reproduce.py` | Recheck the final comparison from the stored moments and quadrature |
| `python verify.py --full` | Recompute all three appendices in temporary storage, compare 128 moment rows and the quadrature with the [reference run](checks/verification-python.txt), then verify the new bounds |
| `python checks/reproduce.py --cpp` | Full check with C++17 on Linux or Windows x64. See the [C++ log](checks/verification.txt) |
| `python lean/check.py --fetch` | With Lean 4.22.0 and Lake, fetch Mathlib dependencies and check [106 public theorems](lean/checks.txt) |

[Verification details and PDF builds](docs/reproduction.md) · [Manual GitHub Actions workflow](.github/workflows/verify.yml) · [Figure source](docs/figures.py)

## Use of large language models (LLMs)

OpenAI Codex also assisted with the 17 December research note, computational checks, Lean extensions and release documentation.

OpenAI Codex assisted with the mathematics, including the pair estimates, critical limit, uniqueness estimates, response expansions and coefficient bounds. It also assisted with typesetting, documentation, figures, numerical programs, Lean proofs and verification runs. The scope of the checks is described in the [reproduction guide](docs/reproduction.md).

## Citation and license

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25236620) · [BibTeX](docs/citation.bib). The concept DOI follows the preprint across versions. Use the version DOI for a particular deposit and the commit for the exact code and supplement.

Jiangjie Qiu. *Density asymptotics for two-species annihilation with unequal diffusivities*. Research manuscript, 16 December 2026. Please include the commit when citing a particular calculation or proof. [Citation metadata](CITATION.cff)

© 2026 Jiangjie Qiu. The manuscript and all original material in this repository, including the code, figures and Lean proofs, are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Full license](LICENSE). Third-party material, including bibliographic records and external dependencies, retains its own terms.

## Other papers in this project

[Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange) · [Planar-LJ-Crystallization](https://github.com/sunyrain/Planar-LJ-Crystallization)
