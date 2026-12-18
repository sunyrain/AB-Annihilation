# Research notes

[中文审读与待解问题](Review.zh-CN.md) · [Verification record](verification/README.md)

## Relative locality and an explicit four-dimensional uniqueness test

[18 December 2026 draft](Critical-Bands.pdf) · [TeX](Critical-Bands.tex) · [Exact checks](check_bands.py) · [Lean](CriticalBands.lean)

The proposed corollary on page 7 is a quantitative sufficient condition for the same-noise uniqueness of the limits of Theorems 7 and 9. Write $d_f\ge d_s$ for the faster and slower diffusivities and $\sigma_s=k_*\sqrt v/d_s$. The range is

$$
d_f/d_s\le2,\qquad \sigma_s\le10^{-6}.
$$

Theorem 11 already gives a qualitative small-noise radius for every bounded contrast. The numerical bound here concerns uniqueness and convergence. It makes no claim about the optimal radius or the size of the region for the asymptotic expansion.

- Pages 1–6 justify the potential and quotient limits and derive two conditional criteria. The heat-weighted split at $p=161/160$ allows $z\le300\,000\,000$ and reaction remainder $b_0\le1/5000$ on the stated band. The moving denominator in (T) uses a different spectral normalization.
- Pages 7–11 use the adjoint derivative (U2), Gaussian resampling and a weighted switching kernel. In units $k=d_s=1$ with $0<\delta=d_f/d_s-1\le1$ and $\sigma_s\le10^4$, they give $z\le180\,000\,000$ and $M_4\le10^{22}M_2$. The reaction criterion still needs (R) at these larger fluctuations.
- Pages 12–13 bound the probability that either species is small somewhere in a rescaled cylinder by $4^{-200}$ per candidate when $\sigma_s\le10^{-6}$. A smaller offset $1/(1000t)$ and a retained fraction $.98$ give a contraction factor below $.90$.

The rational checks cover the splits, 2,401 direct reaction samples, Gaussian constants and the final contraction. Seven Lean lemmas include the pointwise residuals and the scalar absorption steps. The kernel estimate, common-noise construction, conditional derivative and passage to the PDE require mathematical review.

From the repository root run `python -B research/check_bands.py`. From `lean/` with the pinned Mathlib cache run `lake env lean -DwarningAsError=true ../research/CriticalBands.lean`. These lemmas have their own axiom reports and are counted separately from the archived Lean modules. OpenAI Codex assisted with this draft and its checks. Independent review is pending.

## Critical entrance energies and an explicit sufficient bound

Research note for [the four-dimensional uniqueness argument](../source/uniqueness.tex), after (U10)–(U11). Based on the two critical entrance reports of 17 December 2026, especially the second report §§2.2–2.4. The time split is an additional conditional argument. The 59-page manuscript and its two perturbative regimes are unchanged.

[Three-page proof for review](Entrance-Energies.pdf) · [TeX](Entrance-Energies.tex) · [Exact constants](check_entrance.py) · [Lean](../lean/Entrance.lean)

## Conditional reduction

Couple two candidate limits driven by the same initial charge. Use $d_f>d_s>0$, $\delta=d_f-d_s$, $k=k_*$, differences $A=a^1-a^2$, $B=b^1-b^2$, $P=A-B$, and averages $c=(a^1+a^2)/2$, $e=(b^1+b^2)/2$. In particular $A,B$ are signed. For $m=(a^1b^1+a^2b^2)/2$, nonnegativity gives $m\le 2ce$. On a positive strip set $h=A/c$ and $j=B/e$ where the denominators are strictly positive.

The common bulk loss in the two energies follows from
$$
d_fP^2+2\delta PB+\delta B^2=d_sP^2+\delta A^2 .
$$
The cross term in the slow species equation has the same sign as the potential term. The second useful identity is
$$
\frac{A^2}{c}+\frac{B^2}{e}
=\frac{P^2}{c+e}+\frac{(eA+cB)^2}{ce(c+e)}.
$$
This is a lower bound on the energy. To prove contraction one needs an upper bound on the energy relative to the loss.

Let $T^s_u=\exp(u d_s\Delta)$ and $V(t)=\delta\int_0^t T^s_{t-q}(A(q)-\mathbb E A(q))\,dq$. Assume $P=\Delta V$ and stationary second moments. Define
$$
H_A=\frac{\delta}{k}\mathbb E[ch^2],\quad
N_A=\frac{\delta d_f}{k}\mathbb E[c|\nabla h|^2]
 +\delta\mathbb E[(ce-m/2)h^2].
$$
Use $e,j,d_s$ instead of $c,h,d_f$ in the first factors of $H_B,N_B$, keeping $ce-m/2$ in the reaction term. Take any fixed matching convex mixtures $H,N$ of these pairs. Put
$$
E=\mathbb E|\nabla V|^2+H,\quad L=d_s\mathbb EP^2+\delta\mathbb EA^2+N,\quad
S(t)=\sup_{0<u\le t}uE(u).
$$

Assume $S(t)<\infty$, local absolute continuity of $E$ and $E'=-2L$. For every small $s>0$ and every test $f$ supported in frequency on $d_s s|\xi|^2\le p/2$, assume
$$
\operatorname{Var}\langle A(s),f\rangle\le K S(s)\|f\|_2^2,\qquad
pH(s)-2sN(s)\le b S(s)/s,\qquad p>1,\quad K,b\ge0 .
$$
The variance bound is a bound on the spectral measure with respect to $d\xi/(2\pi)^4$. On the band for $t$, Minkowski's inequality applied to small frequency cells at earlier times bounds the spectral density of $V(t)$ by
$\delta^2 K S(t)[(1-e^{-d_s t|\xi|^2})/(d_s|\xi|^2)]^2$.
In $pE-2tL$ discard $-2t\delta\mathbb E A^2$ and frequencies outside the band, where $|\xi|^2(p-2d_s t|\xi|^2)$ is nonpositive. The four-dimensional radial integral gives
$$
(t^p E)'\le (b+zJ_p/16)t^{p-2}S(t),\quad
z=\frac{K\delta^2}{\pi^2 d_s^3},\quad
J_p=\int_0^{p/2}(p-2x)(1-e^{-x})^2\,dx.
$$
Since $t^pE(t)\to0$, integration up to $u\le t$ followed by the supremum yields
$(p-1)S(t)\le (b+zJ_p/16)S(t)$. Strict inequality of the coefficients forces $S=0$. Under the assumptions above, zero potential energy gives $P=0$ and zero quotient energy gives $A=B=0$. Extending to later times uses positive-strip uniqueness.

## A less restrictive explicit test

Keep $p=4/3$ and $b=0$. The bound $1-e^{-x}\le x$ gives $J_p\le p^4/96$, sufficient for $z<162$. Taylor's theorem with the fourth-order remainder gives $0\le1-e^{-x}\le x-x^2/2+x^3/6$ on $[0,2/3]$. The integrand weight is nonnegative there. Thus
$$
J_{4/3}\le\int_0^{2/3}(4/3-2x)(x-x^2/2+x^3/6)^2\,dx
=\frac{9400}{413343}.
$$
A sufficient bound is therefore **$z<275562/1175\approx234.521$**. This improves the explicit estimate for the same $K$. The exact integral test is sharper than this unsplit cubic estimate.

## Retaining the loss over recent times

The [time-split note](Entrance-Energies.pdf) retains $-2t\delta\mathbb E A^2$. For $0<\lambda,\theta<1$, put $C_{p,\lambda}=(\lambda^{1-p}-1)/(p-1)$. The sufficient conditions are

$$
\frac{\delta}{d_s}\frac{p^2}{8} C_{p,\lambda}\le\theta,\qquad
b+\frac{z\lambda^2p^4}{1536(1-\theta)}<p-1.
$$

The early part of $V(t)$ uses the covariance bound on $0<s<\lambda t$. Weighted Cauchy–Schwarz on the rest followed by integration in $t$ costs at most the fraction $\theta$ of the retained square loss. For a fixed spectral value $\omega>0$ the key identity is $\int_0^\infty\omega(p-2t\omega)_+\,dt=p^2/4$. No independence across times is assumed.

If $\delta\le d_s$ and $b=0$, two rational choices give the following tests.

| $p$ | $\lambda$ | $\theta$ | Sufficient range |
|---|---|---|---|
| $4/3$ | $1/8$ | $2/3$ | $z<3456$ |
| $65/64$ | $(9/10)^{64}$ | $4225/4608$ | $z\le1300000$ |

The second row uses a smaller band. Its allowable $b$ is also smaller. Both conditions at $p=4/3$ imply their counterparts for $65/64$ since $H\ge0$. The second line is conservative. For positive $b$ or larger contrast use the displayed general inequalities. The unsplit test remains available at all contrasts. No numerical value of $K$ or $b$ for an actual particle limit is claimed.

## Verification and scope

[Entrance.lean](../lean/Entrance.lean) checks 16 statements spanning the energy algebra, scalar comparison, time split, absorption and threshold arithmetic. Run `python research/check_entrance.py` for a separate standard-library rational calculation. From the repository root with the pinned Lean 4.22.0 and the existing Mathlib cache, run

~~~sh
cd lean
lake env lean -DwarningAsError=true Entrance.lean
~~~

The earlier conditional proof needs sufficiently small $K$ and $b$. The subsequent note above revisits the zero-time representation, the quotient limit and the relative spectral estimate. The formal file for the earlier note does not establish these analytic inputs. Preserve the existing small-contrast and small-fluctuation results.

The separate three-dimensional simulations suggest a positive endpoint gap. The extrapolation has discretization bias. Keep the certified comparison on $0<|r|\le10^{-3}$ unchanged until an adapted stopping lower bound crosses the analytic threshold or an upper bound proves the opposite sign.
