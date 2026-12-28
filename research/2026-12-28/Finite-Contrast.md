# A common Fourier–Hermite projection and a crossing estimate for three-dimensional two-species annihilation

**Jiangjie Qiu** · 28 December 2026 · Working addendum, pending independent mathematical review

OpenAI Codex assisted with the derivations, program construction, interval calculations and presentation. This note is separate from the [v2 paper](https://doi.org/10.5281/zenodo.25314881) and [v3 release](https://doi.org/10.5281/zenodo.25628189). The v2 paper and v3 heat-potential addendum are cited below as [Q] and [H]. The associated programs and the adaptations of their formulas here retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## 1. Problem, result and dependencies

Take the model of [Q, Theorem 1] on $\mathbb Z^3$. The two initial counts at each site form an iid family of pairs across sites, with arbitrary within-site dependence. The initial charge has mean zero and positive variance. The total count after the prescribed time-zero cancellation has finite second moment. Jump rates to each neighbor are $D_A,D_B>0$. Each opposite pair at the same site reacts at a fixed positive rate or instantaneously. Put
\[
 \bar D=(D_A+D_B)/2,\qquad r=(D_A-D_B)/(D_A+D_B),\qquad
 R(r)=c_3(D_A,D_B)/c_3(\bar D,\bar D),
\]
\[
 R_{\rm LC}(r)=\sqrt{4(2-\sqrt{1+r}-\sqrt{1-r})/r^2},\qquad
 \Delta(r)=(R(r)-R_{\rm LC}(r))/r^2 .
\]
Here $c_3$ is the limiting density amplitude in [Q], with the same initial law in numerator and denominator.

**Claim.** Subject to the dependencies below, $0.179925<\kappa<0.183116$ for the coefficient of $r^2$ in $R$. Moreover $\Delta>0.00016$ for $0<|r|\le1/25$. An alternative bound bypasses the old finite mixed integral and gives $\Delta>0.00047$ for $0<|r|\le1/27$. The calculation of these inequalities uses the multiplier comparison itself. It requires no estimate of the remainder in the asymptotic expansion.

Assume the particle limit, normalization and coefficient formulas in [Q, Theorem 1, (51)–(52)]. For the continuum comparison use [H, §§2–5], including the Gaussian degree decomposition, shift representation and comparison for measurable multipliers. Formula (58) of [Q] supplies one-dimensional kernels, specified below. One column of the final result uses the small mixed rectangle from [Q, Appendix C]. Another bounds that rectangle by the projection method of this note. None of these assumptions requires invariance of the initial pair under species exchange. Reversal of the limiting white noise carries the solution at $r$ to the negative of the solution at $-r$, hence $R$ is even.

The new steps are to resolve many orthogonal directions at once, optimize the quadratic crossing against this same projection, and estimate the displacement of the forward and adjoint fields together. A local 27 December estimate retained three perpendicular directions and certified $1/57$ using [Q, Appendix C]. We use no numerical inputs from that estimate.

## 2. Gaussian fields and the comparison identity

Write $P_s=e^{s\Delta}$ for the heat semigroup, $G_s=(8\pi)^{3/4}P_s\dot W$ for smoothed real white noise, $X=G_1(0)$, $S=\operatorname{sgn}X$ and $\mu=\sqrt{2/\pi}$. $X$ is standard normal. Work in real Gaussian $L^2$, identified with the value of a scaling field at $(1,0)$. Lift an input $f$ to $s^{-3/4}f(\dot W_{s,y})$, where the transformed noise integrates a test $h$ as $\dot W(s^{-3/4}h((\cdot-y)/\sqrt s))$. Define
\[
 Tf=\left.\Delta\int_0^1 P_{1-s} f_s\,ds\right|_0,\qquad
 C=I+T,\quad L=C^*,\quad J=I+2T.
\]
On this space $q=\|T\|=\|C\|=3/\sqrt8$, $\|J\|=\sqrt2$, and $C,T$ preserve the homogeneous Wiener chaoses. Constants are killed by $T$. Put
\[
 P=LS,\quad Y=T|X|,\quad V=C|X|,\quad Y_*=V(0)=Y(0),\quad
 P_0=P(0),\quad V_1=\partial_X V(0).
\]
The random variable $P$ is called $L$ in [Q, Appendix B]. An argument in parentheses means substitution for $X$ at fixed perpendicular noise. Norms of traces are on that perpendicular noise. The identities from [Q] are
\[
 \mu R=\mathbb E|u|,\quad u=X+rT|u|,\qquad
 \kappa=A+B,\quad A=\tfrac12\mathbb E Y_*^2,\quad B=\langle P,SY\rangle/\mu.
\]
The $X$ on the right denotes its full lift when needed. For $0<r$, $qr<1$, take a bounded, nonnegative, even function $Z$ of the perpendicular noise alone. Set
\[
 \sigma=\operatorname{sgn}(X+rZ),\qquad
 \delta=\sigma-S=2\mathbf 1_{\{-rZ<X<0\}} .
\]
By [H], $\mu R\ge\mathbb E[\sigma u_\sigma]$, $u_\sigma=X+rT(\sigma u_\sigma)$. Let
\[
 W=\sigma u_\sigma-|X|,\quad d=\delta(X/r+Y),\quad F=d+\sigma TW.
\]
Thus $W=rSY+rF$ and $\sigma W=-\delta|X|+r(Y+TW)$. Since $\mathbb ET=0$ in the sense of expectation, $\mathbb E[\delta X]=-\mathbb E[\delta |X|]$, and $\mathbb E[SY]=0$, the comparison expands to
\[
 \frac{R-1}{r^2}\ge B+\frac{\mathbb E[\delta(X+rV)]}{\mu r^2}
   +\frac{\langle L\delta,SY\rangle+\langle L\delta,F\rangle+\langle P,F\rangle}{\mu}.
 \tag{1}
\]
Indeed expand $\sigma u_\sigma=\sigma X+r\sigma(Y+TW)$ and replace $T^*\sigma$ by $L\sigma-\sigma$ in the pairing with $W$. Below we treat $0<r\le1/20$ when defining majorants. Only intervals with a positive certified lower bound imply a sign conclusion.

## 3. A common finite projection on every chaos

Let $h_i=\mathrm{He}_i/\sqrt{i!}$, $b_j=4^{-j}\binom{2j}{j}$ and $\Pi_n$ be total Wiener degree $n$. With $j=\lfloor(n-1)/2\rfloor$ put
\[
 a_{2j+1}=(-1)^j\mu\sqrt{b_j/(2j+1)},\quad
 a_{2j+2}=a_{2j+1}/\sqrt{2j+2},\qquad w_n=a_n^2.
\]
Use $F_n=\Pi_n P$ at odd $n$, $F_n=\Pi_n Y$ at positive even $n$. This indexed symbol is unrelated to the unindexed $F$ in (1). The time branch is $s>1$ for the adjoint and $0<s<1$ for the forward operation. Write $\epsilon=(-1)^n$, $v=|1-s|/(1+s)$ and
\[
 \pi_n(v)=\frac{3n}{2}\frac{(1-v^2)^{3(n-1)/4}\sqrt{1+v}}{(1+nv)^{5/2}},
 \quad I_n=\int_0^1 \pi_n,\quad J_n^{\rm a,f}=I_n+\int_0^1\pi_n c_{\rm a,f}.
\]
The two corrections of [Q, (58)] are
\[
 c_{\rm a}=(a+4a^2-8a^3)/3,\quad a=(1+nv)/(1+n),\qquad
 c_{\rm f}=\frac{a(1+2\sqrt a)}{3(1+\sqrt a)^2},\quad a=\frac{1+nv}{n(1+v)} .
\]
Use $J_n=J_n^{\rm a}$ for odd $n$, $J_n=J_n^{\rm f}$ for even $n$. The scalar coefficient and remaining squared norm of $F_n$ are
\[
 p_n=a_n(\mathbf1_{n\ {\rm odd}}-I_n),\qquad
 v_n=w_n(J_n-I_n^2).
\]
For even $n$, $\Pi_n V$ has the same perpendicular vectors with scalar coefficient $a_n(1-I_n)$. The norm calculation for either branch holds at either parity if the branch is specified separately. Its derivation in [Q] uses the time weight and Gaussian covariance, independent of the parity of $h_n$.

### 3.1. Reducing a frequency tensor to two radial variables

In the standard isometric symmetric Fourier tensor representation, divide each slot by the normalized Fourier kernel of $X$, proportional to $\exp(-|\xi|^2)$. Squaring that reference kernel makes $u_i=2\xi_i$ independent three-dimensional standard Gaussians. Apart from $a_n$ and the adjoint identity term, the kernel in these coordinates is
\[
 -\int s^\alpha |\eta|^2
   \exp\left((1-s)\sum_i|\xi_i|^2-|1-s||\eta|^2\right)\,ds,\qquad
 \eta=\sum_i\xi_i .
\]
Here $\alpha=3(n-1)/4$ forward and $(3n-1)/4$ adjoint, from the lift and the adjoint formula [Q, (57)]. Indeed each normalized heat coordinate at time $s$ contributes $s^{3/4}$, and the exterior weight is $s^{-3/4}$ or $s^{-1/4}$.

Set $\lambda=(1+\epsilon v)/(1+nv)$. The new Gaussian precision in each spatial component is $(I+v\mathbf1\mathbf1^\top)/(1+\epsilon v)$. Its inverse is $(1+\epsilon v)I-v\lambda\mathbf1\mathbf1^\top$. The Gaussian normalization, the tilted mean $3n\lambda/4$ of $|\eta|^2$ and $|ds/dv|$ give exactly $\pi_n(v)$. Integrate out all but $\ell$ slots. In the generating test $\exp(t\cdot u-|t|^2/2)$ separate the retained test coordinates into $p=\sum_{i\le\ell}t_i/\sqrt\ell$ and orthogonal coordinates $z$. Under the exponential tilt the mean of $\eta$ shifts by $\lambda\sqrt\ell\,p/2$. The remaining generating factor is therefore
\[
 \left(1+\ell\lambda |p|^2/(3n)\right)
 \exp\left((\beta_\ell|p|^2+\tau|z|^2)/2\right),\qquad
 \tau=\epsilon v,\quad\beta_\ell=\tau-\ell v\lambda .
 \tag{2}
\]
The test is finite-dimensional. One can introduce time cutoffs, perform the Gaussian integrals, then remove the cutoffs by the $L^2$ convergence in [Q, Appendix B].

### 3.2. Exact counts of perpendicular coordinates

Use the Fischer inner product for which the normalized monomials $t^\alpha/\sqrt{\alpha!}$ are orthonormal. For $m$ variables the squared norm of $(|t|^2/2)^j/j!$ is $(m/2)_j/j!$ by the binomial series. Hence the coefficient on total Fourier degree $2d$ with collective degree $2j$, omitting the common sign and $a_n$, is
\[
 K_{n\ell dj}=\sqrt{\frac{(3/2)_j(3(\ell-1)/2)_{d-j}}{j!(d-j)!}}
 \int_0^1 \pi_n\,\tau^{d-j}
 \left(\beta_\ell^j+\frac{2j\ell\lambda}{3n}\beta_\ell^{j-1}\right)\,dv .
 \tag{3}
\]
Omit the second summand when $j=0$ and the zero-dimensional radial powers when $\ell=1,j<d$. A real one-noise basis carries Fourier phase $(-i)^{|\alpha|}$, so total degree $2d$ has common sign $(-1)^d$. This sign cancels in each inner product.

Fix $D=22$, $K=12$, $N=1024$. Write
\[
 H_\ell(n,m)=\sum_{1\le d\le D,\,0\le j\le d}K_{n\ell dj}K_{m\ell dj},\qquad
 G_k(n,m)=a_na_m\sqrt{\binom nk\binom mk}
 \sum_{\ell=1}^k(-1)^{k-\ell}\binom k\ell H_\ell(n,m).
 \tag{4}
\]
Set $G_k(n,m)=0$ for $\min(n,m)<k$. To see why (4) is a Gram matrix, project the first $k$ arguments onto the complement of the reference coordinate in every slot. The product of $k$ operators $I-\mathcal P_X$ expands by inclusion and exclusion, with $\mathcal P_X$ the one-slot projection onto that coordinate. Integrating the removed slots is exactly the operation preceding (2). The zero Fourier degree cancels. There are $\binom nk$ equivalent choices of the active slots, mutually orthogonal before symmetrizing, giving the square-root factor. Thus $G_k$ is the matrix of inner products of the perpendicular coefficients of $h_{n-k}(X)$ in the retained sector of degree $k$. This interpretation works across the two branches. The omitted perpendicular energy at $n\le N$ is
\[
 r_n=v_n-\sum_{k=1}^K G_k(n,n)>0 .
\]
Multiplication by $S$ changes only the coordinate $X$. Both the retained and omitted perpendicular sectors are invariant.

The program [rank_projection.py](rank_projection.py) uses $M_{hd}=\int\pi_n v^d\lambda^h$ and
\[
 n M_{hd}=M_{h-1,d-1}+\epsilon M_{h-1,d}-M_{h,d-1}\quad (h,d\ge1).
\]
For each $d$ the integral in (3) is the binomial transform in $j$ of the sequence
$\epsilon^d(-\epsilon\ell)^h(M_{hd}-2hM_{h,d-1}/(3n))$. This is the expansion of the two powers in (3), including the derivative of the first power.

### 3.3. Certified quadrature

All interval computations use python-flint 0.9.0 with 384-bit Arb arithmetic. For the base moments with $h=0$ or $d=0$ and the two corrections, set $v=1-(1-x^4)^4$. Write the fractional power of $1-v^2$ as $(1-x^4)^{3(n-1)}(1+v)^{3(n-1)/4}$. On the Bernstein ellipse of $[0,1]$ of parameter $\rho=6/5$, the program checks
\[
 \Re v>-.0006,\quad |v|<1.02,\quad |1-v^2|<1.004,\quad |v'|<160 .
\]
The check covers the upper boundary by 32768 closed angular intervals. Conjugation and the maximum principle extend it to the entire ellipse. Consequently $\Re(1+nv)>.385$, $|\lambda|<6$, $|\pi_n v'|<10^9$. Both correction arguments have positive real part and modulus below 3. For the forward ratio use $1+(n+1)\Re v+n|v|^2>0$. The square roots are analytic on the chosen branches and each correction has modulus below 100.

Use $M_*=10^9(1.02\cdot6)^{24}$ for the common supremum. The Chebyshev coefficients on the ellipse have modulus at most $2M_*\rho^{-j}$ by the Laurent formula. Truncation at degree 1535 and positivity of the 768-point Gauss–Legendre weights, of sum one on $[0,1]$, give total error at most $4M_*\rho^{-1536}/(1-\rho^{-1})<10^{-88}$. Add a disk of this latter radius before any recurrence. The proof uses positive interval margins, never decimal agreement alone.

## 4. Tails, slices and the mixed coefficient

All bounds in this section are reconstructed in [trace_mixed.py](trace_mixed.py). For $n>N$, [Q, Appendix B.3] and [H] give, with $\beta=.596$,
\[
 1-I_n\le\min(\beta n^{-1/2},3n^{-3/4}),\qquad
 I_n\le\sqrt{1+2/n}\le1+1/n,\qquad
 J_n-I_n\le c/n,\quad c=1.51\ \text{or}\ 1
\]
on the adjoint or forward branch. For clarity, the second lower estimate on $I_n$ follows by bounding $\pi_n$ from below with the factor $(1-v^2)^{3n/4}$ in place of $(1-v^2)^{3(n-1)/4}\sqrt{1+v}$. Integration by parts, $(1+nv)^{-3/2}\le(nv)^{-3/2}$ and a Gaussian integral give
$1-I_n\le n^{-3/4}(3/4)\Gamma(1/4)/(3/4-1/n)^{1/4}<3 n^{-3/4}$.
The forward correction actually satisfies $J_n^{\rm f}-I_n\le(1-1/\sqrt{n+1})/n$ by $c_{\rm f}\le a/3$ and integration up to 1. In particular
\[
 J_n-I_n^2\le \beta n^{-1/2}+(c-\beta^2)/n,\qquad
 J_n-I_n^2\le 1-2I_n+J_n\le3 n^{-3/4}+c/n .
\]
Use Wallis' bound $b_j\le(\pi j)^{-1/2}$, whence
\[
 w_{n\ {\rm odd}}\le c_o n^{-3/2},\quad c_o=\mu^3\sqrt{(N+1)/N},\qquad
 w_{n\ {\rm even}}\le c_e n^{-5/2},\quad c_e=\mu^3\sqrt{(N+2)/N}(N+2)/(N+1).
\]
To sum a power $n^{-p}$ over either omitted parity use the midpoint integral $a^{1-p}/(2p-2)$ starting at $a=N$ or $N+1$, respectively. All tail estimates below use these rules. For example the resulting scalar and perpendicular tail norms of $P$ are below $.001356,.012405$ and those of $Y$ below $.002276,.000273$. The scalar bounds use $(1-I_n)^2\le\beta^2/n$ and $I_n^2\le1+2/n$. Summing the row norms gives
\[
 \|P\|\le p=.42386,\qquad \|Y\|\le y=.57610,\qquad
 \mathbb E[SP]\ge s_*=.20424 .
\]
For the last number sum $a_n p_n$ over the retained odd rows and subtract the product of the two scalar tail bounds for $S,P$ by Cauchy.

### 4.1. Three traces

Index the three traces by $i=0,1,2$, in order $Y_*-\mathbb EY_*,P_0,V_1$. Write $d_i=0,0,1$ for the differentiation order, $k_0=2,1,1$ for the first possible perpendicular degree, and take even, odd, even input orders respectively. For each $k$ the trace vector is
\[
 \xi_{i,k}(n)=h_{n-k-d_i}(0)(n-k)^{d_i/2},
\]
with negative subscripts or wrong input parity giving zero and the zeroth power interpreted as one. Then $Q_i=\sum_{k\le K}\xi_{i,k}^\top G_k\xi_{i,k}$ is its retained squared norm. Here $h_{2j}(0)=(-1)^j\sqrt{b_j}$, $h_{2j+1}(0)=0$. The perpendicular mean in the first trace follows from
\[
 \mathbb E Y_*/\mu=1-\sum_{n\ge2,\ n\ {\rm even}}\frac{b_{n/2-1}}{n}(1-I_n).
\]
Indeed $-a_n h_n(0)=\mu b_{n/2-1}/n$ and the latter coefficients telescope since $b_j-b_{j+1}=b_j/(2j+2)$. The power bounds above give $.83811<\mathbb E Y_*/\mu<.83829$.

For the omitted finite part use $r'_n=(n-1)^{d_i}r_n$ and $h_n^0=|h_{n-k_0-d_i}(0)|$. Set
\[
 \omega_n=\max_{j\le n}\frac{h_j^0}{\sqrt{r'_j}},\qquad
 R_i=\left(\sum_{n\le N}\omega_n r'_n\right)
      \left(\sum_{n\le N}(h_n^0)^2/\omega_n\right)
\]
on the indicated input parity. At each $k$ apply weighted Cauchy to the sum over $n$. Since $\omega$ is nondecreasing, replacing $k$ by $k_0$ increases the second factor by matching equal Hermite indices. Sum by orthogonality in $k$. This proves the omitted finite squared norm is at most $R_i$.

For orders $n>N$, control $T_i=\sum n(n-1)^{d_i}v_n$ on the indicated parity. The three upper bounds are $.000110474,.563005,.555579$. For example the first is at most $c_e[3(N+1)^{-5/4}/2.5+(N+1)^{-3/2}/3]$, the second $c_o[6N^{-1/4}+1.51 N^{-1/2}]$ and the third $c_e[6(N+1)^{-1/4}+(N+1)^{-1/2}]$. Let $n_0$ be the first omitted order. Cauchy with weight $n$ gives, for any $k$,
\[
 \sum_{n>N,\ n\ge k+d_i}\frac{h_{n-k-d_i}(0)^2}{n}
 \le c_{2i}=\sum_{j\ge0}\frac{b_j}{n_0+2j}
 =\frac{\sqrt\pi\,\Gamma(n_0/2)}{2\Gamma((n_0+1)/2)}.
\]
This follows by aligning the first eligible nonzero term with $j=0$ and integrating the binomial series. For $k\le K$ replace $c_{2i}$ by $c_{1i}=[\pi((n_0-K-d_i)/2-1/2)]^{-1/2}$. Indeed with $j=(n-k-d_i)/2$ use $n\ge2j$, Wallis' bound, and the midpoint integral of $j^{-3/2}/(2\sqrt\pi)$.

The total trace square therefore lies between
\[
 \big(\sqrt{Q_i}-\sqrt{c_{1i}T_i}\big)_+^2
 \quad\text{and}\quad Q_i+R_i+c_{2i}T_i+
 2\sqrt{T_i(c_{1i}Q_i+c_{2i}R_i)} .
 \tag{5}
\]
Project for the lower bound. For the upper bound split the high orders into the retained and omitted perpendicular subspaces and apply Cauchy to their two cross terms. The same argument for $P_0+V_1$ uses the vector sum in each Gram form, adds the two square roots for $R_i$ and $T_i$ separately, and takes the larger of each cap. The retained inner product of $P_0,V_1$ is less than $-.27207$. In particular
\[
 \begin{gathered}
 .243941<A<.245027,\quad
 \|P_0\|\le p_0=.80009,\quad \|V_1\|\le v_1=.80968,\quad
 \|P_0+V_1\|\le p_v=.96415,\\
 \|Y_*-\mathbb EY_*\|\le .206594,\qquad
 (Q_0,R_0,c_{10},c_{20})\le(.04137738,.00061419,.025069,.039138).
 \end{gathered}
 \tag{6}
\]

### 4.2. Multiplication by the sign

In the scalar Hermite basis the sign matrix $s_{ij}$ vanishes for equal parities and otherwise
\[
 s_{2a+1,2b}=s_{2b,2a+1}
 =\mu(-1)^{a+b}\sqrt{(2a+1)b_a b_b}/(2a+1-2b).
\]
Integration of the Hermite differential equation on the two half-lines gives this boundary formula. In perpendicular degree $k$ the entry is $s_{i-k,j-k}$, zero if either subscript is negative. Put $G_0(i,j)=p_i p_j$.

The mixed rectangle in [Q, Appendix C] gives
\[
 -.062301<B_{\rm fin}=\mu^{-1}\langle \Pi_{\le127}P,S\Pi_{\le32}Y\rangle<-.062300 .
\]
Add to it $\mu^{-1}\sum_k\sum_{i,j}G_k(i,j)s_{i-k,j-k}$ over odd $i<N$, positive even $j\le N$, with $i>127$ or $j>32$, $0\le k\le K$. The scalar and other additions are approximately $-.0002099794$ and $-.0004529974$.

To bound the omitted pairings, on any invariant subspace write $b,y'$ for the tail norms of $P,Y$ and $d,e'$ for the norms of the low parts after multiplication by $S$ and projection above the opposite cutoff. The loss is at most $(dy'+e'b+by')/\mu$. For each retained $k$ let $M_k$ be the finite sign matrix from the even to the odd orders, and $G_k^{o,e}$ the two diagonal blocks. The squared leakages are
$\operatorname{tr}G_k^o(I-M_kM_k^\top)$ and $\operatorname{tr}G_k^e(I-M_k^\top M_k)$. The even output includes zero at $k=0$, with $Y$'s input there zero. These follow from $S^2=1$. Use the tail norms above for the scalar and combined retained non-scalar sectors, separately.

For the remaining perpendicular sector retain the original small rectangle. Its tails use $\sum r_n$ from the small cutoff to $N$ and the full perpendicular tail beyond $N$. Given the low index set $I$ on one side, opposite cutoff $m$, and $I_k=\{i\in I:i\ge k\}$, put
\[
 D^k_{ij}=\mathbf1_{i=j}-\sum_{u=0}^{m-k}s_{i-k,u}s_{j-k,u}.
\]
A leakage square is at most
$\sum_{i\in I}\sqrt{r_i}\max_{1\le k\le i}\sum_{j\in I_k}|D^k_{ij}|\sqrt{r_j}$.
In fact at fixed $k$, bound twice a product of perpendicular-vector norms $a_i a_j$ by $a_i^2\sqrt{r_j/r_i}+a_j^2\sqrt{r_i/r_j}$, then sum over $k$ using $\sum_k a_i^2=r_i$. This explains the separate, larger original-rectangle tail in the residual estimate.

The three errors are below $.00015218,.00042800,.00047110$. Thus $-.064016<B<-.061911$. Alternatively, recompute the entire small rectangle with $G_0,\ldots,G_K$. Its unrepresented part is bounded by $\sqrt{\sum_{i\le127}r_i\sum_{j\le32}r_j}/\mu$ with odd and even rows respectively. This gives $B>-.066157$ independently of $B_{\rm fin}$. The same sign products also bound $\|\Pi_{\le i}SY\|$ from below. In each retained sector compute the low-output diagonal sum of $M_kG_k^eM_k^\top$, sum those squares, take the square root and subtract the full norm of the omitted $Y$ rows above $N$. Unknown perpendicular sectors from orders up to $N$ are orthogonal to the computed ones. The lower bounds will be used in §9.


## 5. Derivatives and an adapted quadratic test

### 5.1. Derivative bounds

Write $D_G$ for the full Gaussian gradient. The bounds used below are
\[
 \|\partial_XP\|\le d_P=1.16677,\quad
 \|\partial_X^2V\|\le d_{XX}=1.11688,\quad
 \|D_GV\|\le d_V=.52320,\quad
 \|D_G\Pi_{\ge3}CS\|\le d_S=1.19003 .
\]
For the first two squares sum $n p_n^2+(n-1)v_n$ on odd rows and $(n-1)[n w_n(1-I_n)^2+(n-2)v_n]$ on even rows. This uses the loss of at least one $X$ degree in every perpendicular term. For the last two sum $n w_n(1-2I_n+J_n^{\rm f})$ over the specified orders, with the forward bound of §4 on odd rows. Use the midpoint tails of §4 throughout. The traces above thus agree with one-dimensional Sobolev representatives, by approximation with chaos truncations, local one-dimensional trace continuity in $X$ and (5).

We also need $D_*=\partial_X^2V-\partial_XP$. Its scalar part $\mathbb E[D_*|X]$ and perpendicular complement have norms at most
\[
 d_0=.05977,\qquad d_\perp=1.99793 .
 \tag{7}
\]
The scalar square is $\mu^2\sum_{n=2j+1} b_j(I_n-I_{n+1})^2$ because $\sqrt{n+1}\,a_{n+1}=a_n$. The part above $N$ is at most $.511(3+N^{-1/4})^2/(2N)$ by §4. For $n$ odd, $1\le k<n$, the retained perpendicular square adds
\[
 (n-k)\big[(n+1-k)G_k(n+1,n+1)+G_k(n,n)
                -2\sqrt{n+1-k}\,G_k(n+1,n)\big].
\]
For the omitted finite terms add at most $\sum_{n<N,\ n\ {\rm odd}}(n-1)(\sqrt{n r_{n+1}}+\sqrt{r_n})^2$ and for the high orders at most $(\sqrt{T_1}+\sqrt{T_2})^2$. These three parts are orthogonal after differentiation, by output degree and the perpendicular projection.

### 5.2. Choosing a trial from the trace

Take $H$ to be the retained $k=2$ component of $Y_*-\mathbb E Y_*$. Its variance is $W_2=\xi_{0,2}^\top G_2\xi_{0,2}$, with
$.03910257<W_2<.03910258$.
Put $m=.83811\mu$, $c_m=.00018\mu$, $M=3/2$, $Z_0=m+H$, $Z=\min(M,\max(0,Z_0))$. This gives the required even trial, independent of $X$. The clipping bounds below follow from [trial_blocks.py](trial_blocks.py). Here is the construction so that the moment calculation can be repeated without a choice of angular basis.

Denote the integral in (3), excluding the square root, by $K'_{n\ell dj}$. Set
\[
 B_{dj}=-\sum_{\substack{2\le n\le N\\n\ {\rm even}}}
 a_n\sqrt{\binom n2}\,h_{n-2}(0)K'_{n,2,d,j}.
\]
For the two remaining test vectors $x,y$, the matrix $\mathsf A$ of the centered quadratic $H=\sum \mathsf A_{ij}(\zeta_i\zeta_j-\mathbf1_{i=j})$ on independent real standard normals is encoded by the Fischer polynomial
\[
 \frac1{\sqrt2}\sum_{d=1}^D\sum_{j=0}^d(-1)^d B_{dj}
 \frac{(|x+y|^2/4)^j(|x-y|^2/4)^{d-j}}{j!(d-j)!},
 \tag{8}
\]
with degree zero removed in each argument. The factor $1/\sqrt2$ converts an isometric symmetric second tensor into a centered quadratic. The sign is the real Fourier phase in (3).

For any Fischer-unit homogeneous harmonic of degree $\ell$ in three variables, multiplying it by $|x|^{2p}$ gives squared norm $w_{\ell p}=4^p p!(\ell+3/2)_p$. Indeed multiplication by $|x|^2$ has the Laplacian as adjoint, and the Laplacian of the new polynomial has coefficient $4p(p+\ell+1/2)$ times the preceding one. This adjoint relation gives the orthogonal harmonic decomposition by degree, and the harmonic dimension is $\binom{\ell+2}2-\binom\ell2=2\ell+1$. Since $(x\cdot y)^a/a!$ is the reproducing kernel of degree $a$, a term
$|x|^{2(p-j)}|y|^{2(q-j)}(x\cdot y)^{\ell+2j}$ contributes
$(\ell+2j)!\sqrt{w_{\ell p}w_{\ell q}}/w_{\ell j}$ times its coefficient to entry $p,q$ in the angular block $\ell$. Expand (8) to obtain the real symmetric matrices $\mathsf A_\ell$, each of multiplicity $2\ell+1$. The program checks overlap of $2\sum(2\ell+1)\operatorname{tr}\mathsf A_\ell^2$ with the independent Gram expression $W_2$.

The first cumulant of $Z_0$ is $m$, and for $j\ge2$ the cumulant is $2^{j-1}(j-1)!\operatorname{tr}\mathsf A^j$ including multiplicities. The moment generating function is
\[
 \mathbb E e^{s Z_0}=e^{s(m-\operatorname{tr}\mathsf A)}
                     \det(I-2s\mathsf A)^{-1/2}.
\]
At $s=7.5,-12.5$ positive definiteness is checked by leading minors in each block. The $\ell=1$ block has an eigenvalue above $.062$ and one below $-.030$, by negative determinants of $.062I-\mathsf A_1$ and $\mathsf A_1+.030I$. Each occurs at least three times. Under exponential tilting the corresponding scaled three-dimensional chi-square variable has coefficient $\lambda/(1-2s\lambda)$. Its density is bounded by $\phi(1)(1-2s a)/|a|$, where $\phi$ denotes the standard normal density and $a=.062,-.030$ on the respective side. This follows from maximizing the chi-square density at 1. Convolution with the remaining independent variables preserves the upper bound. Hence the $j$th overshoot moment above $M$ or below zero is bounded by
\[
 \mathbb E e^{s(Z_0-u)}\ \phi(1)\frac{1-2s a}{|a|}\frac{j!}{|s|^{j+1}},
 \qquad (s,u)=(7.5,M),\ (-12.5,0).
\]
Integrate the tilted density against $x^j e^{-|s|x}$ on $x>0$ to see this. Binomial expansion at $M$ and the sign at zero yield
\[
 \begin{array}{c|rrrrrr}
 j&1&2&3&4&5&6\\ \hline
 \ell_j\le\mathbb E Z^j&.6684436&.4853859&.3805712&0&.2910551&0\\
 u_j\ge\mathbb E Z^j&.6687778&.4862824&.3827598&.3260955&.3011432&.3019600
 \end{array}
\]
and $\|Z-Z_0\|\le\eta=.00907669$. Also $\operatorname{Var}(Z^2-MZ)\le v_0=.00488654$. The latter bound is computed for $Z_0$. Clipping sends the nonnegative values of $Z_0^2-MZ_0$ outside $[0,M]$ to zero and decreases their distance to the negative uncut mean.

### 5.3. Comparison data

In formulas using $W_2$ use its lower or upper bound as required by monotonicity. Set
\[
 \begin{split}
 d_m&=\sqrt{c_m^2+.206594^2},\qquad
 e_0=\sqrt{c_m^2+\big(\sqrt{Q_0-W_2+R_0}+\sqrt{c_{20}T_0}\big)^2},\\
 e&=e_0+\eta,\qquad e_m=\max(m+c_m-\ell_1,u_1-m),\\
 \gamma&=(m^2+W_2)/2-\sqrt{W_2 c_{10}T_0}-e_0\eta-\eta^2/2,\\
 \Gamma^+&=(m^2+W_2)/2+mc_m+\sqrt{W_2 c_{10}T_0}+e_0\eta .
 \end{split}
 \tag{9}
\]
Here and below use the rounded upper bounds for $Q_0,R_0,c_{10},c_{20},T_0$. We have $\|Y_*-m\|\le d_m$, $\|Y_*-Z_0\|\le e_0$, and $E_*=Y_*-Z$ satisfies $\|E_*\|\le e$, $|\mathbb E E_*|\le e_m$. In addition
\[
 .242264<\gamma\le\Gamma:=\mathbb E ZY_*-\mathbb E Z^2/2\le\Gamma^+ .
\]
Indeed the retained inner product of $H$ with the nonconstant trace is $W_2$. The finite-sector remainder is orthogonal, and the high orders in this direction cost at most $\sqrt{W_2 c_{10}T_0}$. Replacing $Z_0$ by $Z$ adds $\langle Z-Z_0,Y_*-Z_0\rangle-\|Z-Z_0\|^2/2$.

## 6. Crossing norms and the displacement shared by two terms

Write $g=-rzZ$, $b_x=e^{-(rx)^2/2}$ and $b=b_{zZ}$ for $0\le z\le1$. Integrating on the negative crossing means replacing $\mathbb E[\delta f(X)]$ by $\mu r\int_0^1\mathbb E[Zb f(g)]\,dz$. The fibers with $Z>0$ admit an ordinary change of variable, and those with $Z=0$ contribute zero. Set $V(g)=Y_*+gV_1+D(g)$ and $\Delta P=P(g)-P_0$. One-dimensional absolute continuity and Cauchy give
\[
 \|\sqrt b\,\Delta P\|\le d_P\sqrt{rzM/\mu},\qquad
 \|\sqrt b\,D(g)\|\le d_{XX}(rzM)^{3/2}/\sqrt{3\mu}.
 \tag{10}
\]
For the second estimate use $D(g)=\int_g^0(x-g)\partial_X^2V(x)\,dx$. The weight is bounded by $e^{-x^2/2}$ on the segment. On extending to the negative half-line, simultaneous reflection of all the noise gives half the squared derivative norm and $\phi(0)=\mu/2$. The first estimate uses the constant kernel on the segment. All these estimates allow dependence of $Z$ on the other coordinates.

### 6.1. Two norms and a leading sign

Let $t=9/20$, $x=0$ or $t$, and define
\[
 \begin{split}
 \beta_0&=u_3/3-M\ell_2/2+Me^2+M\Gamma^+
                  +e\sqrt{v_0}+e_m(Mu_1-\ell_2),\\
 U_x&=\left[\beta_0+x^2u_1-2x\Gamma^+
 +r\big[M(\ell_2/2-\Gamma^+)+x\ell_2-(1-r)u_3/3\big]_+
 +r^2 M^3v_1^2/3\right]^{1/2}
 +d_{XX}r^{3/2}M^2/\sqrt{12\mu},\\
 w&=y/(1-qr).
 \end{split}
 \tag{11}
\]
Then $\|d-x\delta\|\le\sqrt{2\mu r}\,U_x$ and $\|W\|\le r w$.
For the former, the normalized square is $\int_0^1\mathbb E[Zb(Y(g)-zZ-x)^2]\,dz$. Pay for $D(g)$ by (10) and Minkowski. The linear $gV_1$ is odd in the perpendicular noise and has no cross term with the remaining even part. Dropping $b$ in that part, the integral is
\[
 \mathbb E[Z(E_*-x)^2+(1-r)Z^2(E_*-x)+(1-r+r^2)Z^3/3].
\]
Use $\mathbb E ZE_*=\Gamma-\mathbb E Z^2/2$, bound $\mathbb E ZE_*^2\le Me^2$, and center $Z^2-MZ$ in its product with $E_*$. The covariance costs at most $e\sqrt{v_0}$ and the product of means at most $e_m(Mu_1-\ell_2)$. The coefficient of $\Gamma$ is $M(1-r)-2x>0$, and that of $\mathbb E Z^2$ is $-M(1-r)/2+rx<0$. These signs give (11).

For the latter norm use $W=r\sigma Y+\delta X+r\sigma TW$. The squared norm of $\sigma Y+\delta X/r$ differs from $\|Y\|^2$ by
\[
 -2\mu r\int_0^1 z\,\mathbb E[Z^2 b(Y(g)-zZ)]\,dz .
\]
This integral after the factor $-2\mu r$ is positive. Indeed a lower bound, using (10), parity and $1-b\le r^2M^2/2$, is
\[
 (1-r^2M^2/2)\ell_3/6-r u_3/3-e\sqrt{u_4}/2
 -2\sqrt{u_4}d_{XX}(rM)^{3/2}/(7\sqrt{3\mu})>0 .
\]
This proves the assertion for $W$. In particular $\|F\|\le f_*=\sqrt{2\mu r}U_0+rq w$.

### 6.2. A common parabolic profile

Since $T=(J-I)/2$ and $\mathbb E PY=0$, on writing $x=-X/r$ on the crossing we get
\[
 \langle P,F\rangle=
 \langle P,\delta[V-(1+r/2)x]\rangle+
 \tfrac12\langle\sigma P,JW\rangle-\tfrac r2\langle P,TW\rangle .
 \tag{12}
\]
Treat the first term here together with the explicit crossing in (1). The latter is $\int_0^1\mathbb E Zb(V(g)-zZ)\,dz$. Its constant part is at least $\Gamma-r^2\sqrt{2A u_6}/6$ because dropping the density on the negative term improves the lower bound. The term $gV_1$ vanishes by parity. After division by $\mu$, the first term of (12) is $r\int\mathbb E Zb P(g)(V(g)-(1+r/2)zZ)\,dz$. Subtract $P_0(Y_*-(1+r/2)zZ)$ by parity.

The remaining second derivative of $V$ from the first crossing and the term $\Delta P(1-z)Z$ from (12) have a common integral. Dividing their joint contribution by $r$ and putting $u=-X/r$ in the derivative integrals gives
\[
 r\int_0^M\mathbb E\left[
 V''(-ru)\int_u^Z(x-u)b_x\,dx
 -P'(-ru)\int_u^Z(Z-x)b_x\,dx\right]du .
 \tag{13}
\]
Both inner integrals are taken as zero for $u>Z$. Replacing $b_x$ by $b_u$ makes both weights identical to $b_u F_u$, $F_u=(Z-u)_+^2/2$. Each error is at most $r^2 M^2 b_u F_u/2$. This is where (7) and the *difference* of derivatives enter.

Now $\int\mathbb E F_u^2\,du\le v_F=u_5/20$. Put
\[
 a_0=\ell_3/6,\quad a_1=a_0-u_4/(12M),\quad
 a_2=a_0-u_4/(4M)+\ell_5/(10M^2),\quad
 l_F=(a_0^2+3a_1^2+5a_2^2)/M .
\]
Then $\int(\mathbb E F_u)^2du\ge l_F$. Indeed project onto the first three shifted Legendre polynomials $1,1-2u/M,1-6u/M+6u^2/M^2$. Their inner products are bounded below by $a_0,a_1,a_2>0$ since the moments of $F_u$ of orders $0,1,2$ in $u$ are $Z^3/6,Z^4/24,Z^5/60$. Thus the perpendicular part of (13) uses only $v_F-l_F$. Cauchy as in (10), now with $du$ in place of $dx/r$, bounds the joint loss and the constant density correction by $r C_1$, where
\[
 C_1=\sqrt{r/\mu}\left(d_0\sqrt{v_F}+d_\perp\sqrt{v_F-l_F}
      +(d_P+d_{XX})\sqrt{v_F}\, r^2M^2/2\right)+r\sqrt{2A_+u_6}/6 ,
 \tag{14}
\]
with $A_+=.245027$.

The residual $\Delta P[E_*-(r/2)zZ]$ has derivative kernels, in the same variables, bounded by $b_u[(Z-u)_+|E_*|+r(Z^2-u^2)_+/4]$. Their two norms cost $M^{3/2}e/\sqrt3$ and $(r/2)\sqrt{2u_5/15}$. The term $P_0 gV_1$ has a one-sided loss bounded using $4P_0V_1\le(P_0+V_1)^2$. The other products $\Delta P\,gV_1$ and $P(g)D(g)$ use (10) and Cauchy. The remaining loss is at most $r C_4$, with
\[
 \begin{split}
 C_4={}&d_P\sqrt{r/\mu}\left(M^{3/2}e/\sqrt3+(r/2)\sqrt{2u_5/15}\right)
 +r M^2 p_v^2/8\\
 &+\tfrac25 r M^2 d_P\sqrt{rM/\mu}\,v_1+
 \frac{d_{XX} r^{3/2}M^{5/2}}{\sqrt{3\mu}}
       (2p_0/5+d_P\sqrt{rM/\mu}/3).
 \end{split}
 \tag{15}
\]
For use below one also has
\[
 \mathbb E d\ge\mu r(\gamma-r(C_\circ+u_2/2))>0,\qquad
 C_\circ=\tfrac25\sqrt{u_5}d_{XX}\sqrt{r/(3\mu)}+r\sqrt{2A_+u_6}/6 .
\]
Here the uncombined displacement estimate retains $Z^{5/2}$ before applying Cauchy to the integral remainder for $V$. Its derivative factor has squared integral at most $d_{XX}^2/\mu$ on the negative half-line, as in (10).


## 7. The odd displacement and its centered primitive

We prove $\langle L\delta,SY\rangle/\mu\ge-r C_2$. Put $\mathcal B=\{|X|<rZ\}$, $\delta_o=-S\mathbf1_{\mathcal B}$, $D_o=\mathbb E[\delta_o|X]$ and $E_o=\delta_o-D_o$. Write
\[
 \begin{split}
 K_Z&=\sqrt{(u_2-\ell_1^2)/3},\qquad H_0=\sqrt{\mu u_3/3},\\
 H_2^2&=\mu\min\left\{(u_3-\ell_1^3)/3,\
  (u_3-\ell_1\ell_2)/2-[2(\ell_2-u_1^2)]^{3/2}/12\right\},\\
 J_E&=\left(2\sqrt{\pi/2}\sqrt{\mu K_Z}\,H_2\right)^{1/2}.
 \end{split}
\]
Then
\[
 \|E_o\|^2\le\mu r K_Z,\quad
 \sum_{n\ge1}\frac{\|\Pi_n E_o\|^2}{n}\le H_2^2 r^3,\quad
 \sum_{n\ge1}\frac{\|\Pi_n D_o\|^2}{n}\le H_0^2 r^3 .
 \tag{16}
\]
For the first use an iid copy $Z'$ and the maximum Gaussian density. The integral of $\operatorname{Var}\mathbf1_{\{Z>x\}}$ over $x\ge0$ is $\mathbb E|Z-Z'|/2$. Writing $Q_Z$ for the quantile function, this equals $\int_0^1(2s-1)Q_Z(s)\,ds\le\sqrt{\operatorname{Var}(Z)/3}$ by ordering two independent uniforms.

For the second use the primitive in $X$ of $\delta_o\phi$ divided by $\phi(x)$, equal to $\int_{|x|}^{rZ}\phi(y)/\phi(x)\,dy$ for $|x|<rZ$ and zero outside. Centering at fixed $x$ gives the corresponding primitive of $E_o$. The difference of its uncentered values at $Z,Z'$ is at most $|(rZ-|x|)_+-(rZ'-|x|)_+|$. Hence the squared norm after centering is at most $\mu r^3\int_0^\infty\operatorname{Var}((Z-u)_+)\,du$. Jensen bounds the integral by $(\mathbb E Z^3-(\mathbb E Z)^3)/3$. Also the iid difference formula, integrated in $u$, gives exactly
\[
 \frac{\mathbb E Z^3-\mathbb E Z\,\mathbb E Z^2}{2}
   -\frac{\mathbb E|Z-Z'|^3}{12}.
\]
Use $\mathbb E|Z-Z'|^3\ge(2\operatorname{Var}Z)^{3/2}$. The uncentered primitive, and hence its conditional mean, has squared norm at most $H_0^2r^3$. Integration by parts bounds the pairing of each displacement with any finite chaos polynomial by the primitive norm times $\|\partial_X f\|\le\|D_G f\|$. Duality proves (16).

Split
\[
 SY=(m\mu-1)X+m\Pi_{\ge3}S+S(V-m).
\]
The first term contributes nonnegatively because $CX$ has scalar coefficient $1-I_1=1/4$, its perpendicular linear part pairs to zero, and $m\mu-1<0$. For the last term let $U=V-m$. For a normalized Hermite coefficient of multi-index $\alpha=(j,\alpha')$, $|\alpha|=n$, integration by parts on the two half-lines gives
\[
 n(SU)_\alpha=\sum_{\alpha_\ell>0}\sqrt{\alpha_\ell}
           (S\partial_\ell U)_{\alpha-e_\ell}
     +\mu\sqrt j\,h_{j-1}(0)U(0)_{\alpha'} .
\]
The final term is zero at $j=0$. Polynomial approximation is justified by the derivative bounds and the continuous trace. Divide by $n$ to obtain a regular vector $R_n'$ and a jump vector $J_n'$. Cauchy, Parseval and the increase of $(2j+1)b_j$ yield
\[
 \sum n\|R'_n\|^2\le d_V^2,\qquad
 \|J_{2j+1}'\|\le\mu d_m\sqrt{b_j/(2j+1)} .
\]
Each fixed $\alpha'$ corresponds to at most one first index at total degree $n$. For $E_o$ use (16) with the regular vector and the derivative norm $d_S$ for the step part. For the jump use the binomial integral
\[
 \sum_{j\ge0}\frac{b_j}{1+t'(2j+1)}
 =\int_0^\infty e^{-x}(2\sinh(t'x))^{-1/2}dx
 \le\sqrt{\pi/(2t')}.
\]
Taking $t'=r^2H_2^2/(\mu K_Z)$ and applying Cauchy with weights $1/n+t'$ gives $\sum_j\|\Pi_{2j+1}E_o\|\sqrt{b_j/(2j+1)}\le J_E r$.

To handle the scalar $D_o$ put $g_i(x)=e^{-x^2/2}h_i(x)$. Then
\[
 g_{2j}^2+g_{2j+1}^2\le b_j,\qquad
 |g_{2j+1}(x)|\le |x|\sqrt{(2j+1)b_j}.
 \tag{17}
\]
Indeed the derivative of the sum is $-2x g_{2j+1}^2$, and $g_{2j+1}'+xg_{2j+1}=\sqrt{2j+1}\,g_{2j}$. Thus the coefficient of $D_o$ in degree $n=2j+1$ has modulus at most $\mu r^2 u_2\sqrt{n b_j}/2$. With the same §4 tails, the program bounds
\[
 \sum_{j\ge0} b_j\|L h_{2j+1}(X)\|^2\le h_J=2.35173,\qquad
 \sum_{j\ge1} b_j |1-I_{2j+1}|\le h_I=1.83662 .
\]
Pair this coefficient against the scalar projection of the step and against the regular vector using $L h_n$. Use (16) and $h_J$ for the jump. Together the bounds are
\[
 C_2=q d_m J_E+\sqrt r\,H_2(m d_S+q d_V)/\mu
     +d_m\sqrt{h_J}H_0\sqrt r
     +r u_2(m\mu h_I+d_V\sqrt{h_J})/2.
 \tag{18}
\]

## 8. The positive part of the shift defect

Let $\mathcal D=(JJ^*-I)_+$. The shift in [H, §3] has weights $\sqrt{(j+1)/(j+1/2)}$ on every positive chaos. Hence $\mathcal D$ vanishes on the shift ground level and on constants, acts by $1/(2j-1)$ for $j\ge1$, and $\|\mathcal D\|=1$. Expanding $L=(I+J^*)/2$ gives
\[
 \langle L\delta,\delta\rangle\ge\|L\delta\|^2-\|\mathcal D^{1/2}\delta\|^2/4 .
 \tag{19}
\]
A useful scalar formula on *every* order is
\[
 d_n^*=\langle\mathcal D h_n(X),h_n(X)\rangle
 =4(J_n^{\rm a}-I_n)+
 \frac4{\sqrt\pi}\frac{\Gamma(\alpha+1)}{\Gamma(\alpha+3/2)}
            \frac{\sqrt n}{(n+1)^2},\qquad \alpha=3(n-1)/4 .
 \tag{20}
\]
Indeed $\mathcal D=JJ^*-I$ plus the ground projection on each positive chaos. The former expectation is $4(J_n^{\rm a}-I_n)$. To compute the latter, in the shift model write $x=|\eta|^2$ and $u=\sum|\xi_i-\eta/n|^2/x$. The scalar tensor has radial profile $x^\alpha e^{-(1/n+u)x}$ with measure $x^{1/2}dx$ and relative radial measure proportional to $u^{2\alpha-1}du$. The Laplace transform in [H] gives ground vector $x^{-1/2}e^{-x}$. Thus the squared fraction in the ground level equals
\[
 \frac{2^{2\alpha+2}\Gamma(\alpha+1)^2}{\sqrt\pi\,\Gamma(2\alpha+3/2)}
 \frac{\int_0^\infty u^{2\alpha-1}(1+1/n+u)^{-2\alpha-2}\,du}
      {\int_0^\infty u^{2\alpha-1}(1/n+u)^{-2\alpha-3/2}\,du}.
\]
Beta integration and duplication give the second term of (20). At $n=1$ use $u=0$ directly, yielding $2/\pi$.

For the scalar part $D=\mathbb E[\delta|X]$, (17) bounds the sum of the squared coefficients at $2j,2j+1$ by $\mu^2r^2 u_1^2 b_j$ by integration of the two-vector. The order-one coefficient alone gains a factor $(rM)^2\le .01$ in its square. We use
\[
 .01 d_1^*+\sum_{j\ge1} b_j\max(d_{2j}^*,d_{2j+1}^*)\le h_D=1.59393 .
\]
For the pair tail starting at $n=2j=N$, the ground term is at most $3/n^2$ by Cauchy applied to gamma integrals, $\Gamma(\alpha+1)/\Gamma(\alpha+3/2)\le1/\sqrt{\alpha+1/2}$. Use $d_n^*\le6.04/n+3/n^2$, $b_j\le .8/\sqrt n$ and the midpoint integral from $N-1$. For $\delta-D$ the centered variance argument of (16) gives squared norm at most $2\mu rK_Z$. The triangle inequality therefore yields
\[
 \|\mathcal D^{1/2}\delta\|/\sqrt{2\mu r}
    \le \sqrt{K_Z}+u_1\sqrt{h_D\mu r/2}.
 \tag{21}
\]

## 9. Concentration on the crossing band

The low-order masses of $SY$ and a test function supported on $\mathcal B$ have complementary bounds. For the following cutoffs use the retained lower bounds of §4.2, with the weights in the last row.

| $i$ | 1 | 3 | 5 | 7 | 11 | 15 | 23 | 31 | 47 | 63 | 95 | 127 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $L_i\le\|\Pi_{\le i}SY\|$ | .37776 | .44923 | .47587 | .49065 | .50732 | .51686 | .52786 | .53428 | .54176 | .54616 | .55133 | .55439 |
| $w_i'$ |179|163|122|102|85|71|60|50|42|35|30|25|

Use $w'_\infty=20$ on the final block and write $w'_{i+}$ for the next weight. Set
\[
 a_i=\mu Mr e^{(rM)^2/2}\sum_{j=0}^{\lfloor i/2\rfloor}b_j,\qquad
 h=\min\left(y,\sqrt{\left(\frac{y^2}{w'_\infty}
 -\sum_i L_i^2\left(\frac1{w'_{i+}}-\frac1{w'_i}\right)\right)
 \left(w'_\infty+\sum_i a_i(w'_i-w'_{i+})\right)}\right).
 \tag{22}
\]
For any unit vector $U$ supported on $\mathcal B$ we claim $\|\Pi_{\le i}U\|^2\le a_i$. By duality, bound the norm on $\mathcal B$ of a unit polynomial $\sum_{j=0}^i h_j(X)U_j$ of total degree at most $i$. Apply Cauchy in $j$ and enlarge the band to $|X|\le Mr$. By (17) the Gaussian density times the sum of the squared Hermite values is at most $\phi(0)e^{(rM)^2/2}\sum_{j\le\lfloor i/2\rfloor}b_j$. Integrate over the interval and use $\sum\|U_j\|^2=1$. The exponential compensates for the difference between $e^{-x^2}$ in (17) and the weight $e^{-x^2/2}$.


Group the orders between successive cutoffs into blocks, including the infinite tail. Since $J$ preserves the blocks and has norm $\sqrt2$, apply weighted Cauchy to $\langle U,J SY\rangle$ with weights $w_i'$ for $U$ and $1/w_i'$ for $SY$. Summation by parts, using the decreasing weights, gives precisely
\[
 \|\mathbf1_{\mathcal B} J SY\|\le\sqrt2\,h .
\]
The negative half of that band costs only $h$ because $J SY$ is odd under simultaneous reflection and $Z$ is even.

### 9.1. Completing the crossing square

Using (10) on the negative crossing $\mathcal B_-=\{-rZ<X<0\}$ gives
\[
 \|\mathbf1_{\mathcal B_-}Y\|\le y_B=
 \sqrt{\mu Mr/2}\left[\sqrt{2A_+}+\frac{rM(1+v_1)}{\sqrt3}
               +\frac{d_{XX}(rM)^{3/2}}{\sqrt{12\mu}}\right].
\]
Indeed integrate the squared norm of $Y(g)=Y_*+g V_1-|g|+D(g)$ against $\mu r Z b\,dz/2$ by Minkowski. Now $W/r=SY+F$, so $T=(J-I)/2$ gives
\[
 \|\mathbf1_{\mathcal B_-}TW\|\le r h_*,
 \quad h_*=\min(qw,(h+y_B)/2+q f_*).
\]
The cross term in $\|F-t\delta\|^2$ sees only this band. Therefore
\[
 \|F-t\delta\|^2/(2\mu r)
 \le M_*'=U_t^2+2 U_t\sqrt{r/(2\mu)}\,h_*+r(qw)^2/(2\mu).
\]
Extract $t\delta$ from $F$ in $\langle L\delta,F\rangle$. By (19), completing the square in $\|L\delta\|$ gives a lower bound
$-\|F-t\delta\|^2/(4t)-t\|\mathcal D^{1/2}\delta\|^2/4$.
Using (21) gives $\langle L\delta,F\rangle/\mu\ge-r C_3$, with
\[
 C_3=\frac{M_*'}{2t}+\frac t2(\sqrt{K_Z}+u_1\sqrt{h_D\mu r/2})^2 .
 \tag{23}
\]

### 9.2. Last two products

Put
\[
 B_P=\sqrt{\mu Mr}\left(p_0+d_P\sqrt{rM/(2\mu)}\right),\qquad
 e_P=s_*-\sqrt{2\mu r u_1}\,B_P>0.
\]
Reflection and (10) give $\|\mathbf1_{\mathcal B}P\|\le B_P$. Since $\|\delta\|^2\le2\mu r u_1$, $\mathbb E[\sigma P]\ge e_P$. Expand $W/r=SY+d+\sigma TW$ in the last line of (12). In the leading term only the even part $\mathbf1_{\mathcal B}$ of $\sigma$ contributes, by reflection. In the next term $\langle\sigma P,Jd\rangle$ the product of means is nonnegative by §6.2, as $J$ preserves the mean. Removing this product permits the norm $\sqrt{p^2-e_P^2}$. Bound the remainder by $\|J\|=\sqrt2$ and $\|T\|=q$. The last two terms of (12) divided by $\mu$ have joint loss at most $r C_5$, with
\[
 C_5=\frac{\sqrt{p^2-e_P^2}\,U_0\sqrt{2\mu r}+prqw+B_P h}{\sqrt2\,\mu}
    +\frac{p q w r}{2\mu}.
 \tag{24}
\]

## 10. Certified intervals and limitations

All five costs are nonnegative nondecreasing majorants in $0<r\le1/20$. In (11) the positive part multiplies a nondecreasing affine expression. In (22) the weights decrease, so the second factor is nondecreasing. The quantity $e_P$ stays positive and decreases. The auxiliary sign conditions in §§6 and 9 have their worst bounds at the upper endpoint. The binomial expansion and the tangent bound for the square root in [H, §13] give
$R_{\rm LC}\le1+(5/32)r^2+.085r^4$ since $4(21/1024)/(1-r^2)<.085$.
By (1), (12) and (14)–(24),
\[
 \boxed{\displaystyle
 \Delta(r)>.242264+B_--5/32-r\sum_{i=1}^5 C_i(r)-.085r^2 }
 \tag{25}
\]
where $B_-=-.064016$ with the old rectangle or $-.066157$ without it. Every row applies to the entire interval $0<|r|\le1/n$ by evenness. Multiply bounds on $\Delta$ by $r^2$ to obtain bounds on the original difference.

The following costs are rounded *up* in millionths at $r=1/n$. The last two columns are floors of the rational right side in (25) on the same scale, using these upward roundings. A negative entry means this estimate does not decide the sign.

| $n$ | $C_1$ | $C_2$ | $C_3$ | $C_4$ | $C_5$ | sum | with rectangle | without |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|100|19710|112845|111877|13647|48217|306296|18926|16785|
|75|22877|119725|117555|17035|58316|335508|17509|15368|
|57|26392|127517|124608|21317|70478|370312|15475|13334|
|50|28265|131733|128708|23839|77388|389933|14165|12024|
|40|31783|139765|137095|29060|91205|428908|11222|9081|
|32|35768|149031|147750|35783|108220|476552|7022|4881|
|30|37017|151971|151359|38078|113861|492286|5494|3353|
|28|38405|155255|155526|40733|120300|510219|3667|1526|
|27|39159|157047|157861|42225|123875|520167|2615|474|
|26|39959|158952|160393|43844|127725|530873|1454|−687|
|25|40808|160984|163147|45607|131884|542430|164|−1977|
|24|41714|163155|166157|47534|136391|554951|−1273|−3414|

In particular, using [Q, Appendix C], **$\Delta>0.00016$ up to $1/25$**, corresponding to a diffusion-rate ratio up to $13/12$. Omitting that numerical input, **$\Delta>0.00047$ up to $1/27$**, corresponding to $14/13$. The inequality at $1/25$ follows already from the rational lower bound $103/625000$. The argument gives no optimal endpoint or conclusion for arbitrary contrast. The first failing rows for this particular budget are $1/24$ with and $1/26$ without the old rectangle. They are limitations of the estimates and do not constitute counterexamples to the amplitude inequality. The particle limit and the comparison theorem still depend on their original analytic proofs.

Run the four source files together via `python -B verify.py` with python-flint 0.9.0. The short mode `python -B verify.py --budget` uses only the listed rounded constants. The full run verifies all new interval inputs and both versions of (25), retaining the old rectangle as the explicitly identified input to the first version. See [certificate.log](certificate.log) for the full run and [README.md](README.md) for the independent cross-checks. The source files neither fetch data nor need a project checkout.
