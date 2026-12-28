# 三维 AB 湮灭振幅和 Lee–Cardy 超额的局部严格增长区间

Jiangjie Qiu · 2026 年 12 月 28 日 · 独立工作稿，尚待数学审读。OpenAI Codex 协助推导、程序、核算及排版。

[英文 PDF](AB-slope-windows.pdf) · [LaTeX](AB-slope-windows.tex) · [Arb 证书程序](slope_certificate.py) · [核算日志](slope.log)

[前置投影工作稿](../AB-projection-addendum.pdf) · [前置区间证书](../certificate.log) · [同日成果汇总](../README.md)

## 结论和依赖

采用同日单独的投影工作稿《A common Fourier–Hermite projection and a crossing estimate for three-dimensional two-species annihilation》（简称 P）第一节的三维平衡模型和第二节高斯热势表示。前置解析假设是 [v2](https://doi.org/10.5281/zenodo.25314881) 主稿的粒子极限与振幅归一化、[v3](https://doi.org/10.5281/zenodo.25628189) 的算子界和可测乘子比较，以及 P 的高斯输入。令 $r=(D_A-D_B)/(D_A+D_B)$，$\bar D=(D_A+D_B)/2$，
\[
 R(r)=\frac{c_3(D_A,D_B)}{c_3(\bar D,\bar D)},\quad
 R_{\rm LC}(r)=\sqrt{\frac{4(2-\sqrt{1+r}-\sqrt{1-r})}{r^2}},\quad
 G=R-R_{\rm LC}.
\]
零点处两比值均为一。这里考察超额 $G$ 本身的增长。对任意 $0\le s<t$，有以下有限区间割线界。

| 函数 | 上端点 | 比较不等式 | v2 附录 C 旧矩形 |
|---|---:|---|---|
| $R$ | $t\le1/500$ | $R(t)-R(s)>.015(t^2-s^2)$ | 无需 |
| $G$ | $t\le1/5000$ | $G(t)-G(s)>.0014(t^2-s^2)$ | 无需 |
| $G$ | $t\le1/4500$ | $G(t)-G(s)>.0019(t^2-s^2)$ | 采用 |

[既有 Subcritical-Response 草稿第 9 节](https://github.com/sunyrain/AB-Annihilation/blob/afd8caa560e4490561cbdc5d93c7cb3f6918a8c1/research/Subcritical-Response.tex)已给出定性的局部斜率结论。本稿用冻结乘子的方法把半径和割线下界定量化，允许非线性场在零点有原子。所得不等式也给出存在普通导数时的导数下界，但没有证明每一个对比点的普通导数均存在。投影工作稿确认 $G>0$ 到 $1/25$。此处没有把单调区间推到该端点。

## 一　冻结实际解的符号

$X$ 为标准正态热坐标，$S=\operatorname{sgn}X$，$\mu=\sqrt{2/\pi}$。以下范数取高斯 $L^2$，切片时只对正交噪声积分。$T$ 为 P 第 2 节的热势拉普拉斯，$J=I+2T$，$q=\|T\|=3/\sqrt8$，$\|J\|=\sqrt2$。记
\[
 Y=T|X|,\quad V=Y+|X|,\quad Y_*=V(0),\quad P=(I+T^*)S,\quad B=\mu^{-1}\langle P,SY\rangle.
\]
这里随机变量 $P$ 的含义由上下文区分。使用投影稿第四、五节和第九节给出的界。无需旧矩形时 $B_-= -.066157$，采用时 $B_-= -.064016$，均有 $B>B_-$。所需其余输入为
\[
 \begin{gathered}
 \|Y\|\le y=.57610,\quad \|P\|\le p=.42386,\quad \mathbb E SP\ge s_*=.20424,\quad
 \|T^* S\|\le p_*=\sqrt{1+p^2-2s_*},\\
 \|Y_*\|\le\alpha=\sqrt{2A_+},\quad A_+=.245027,\quad\mathbb E Y_*\ge.83811\mu,\quad
 \|P(0)\|\le p_0=.80009,\quad\|\partial_X V(0)\|\le v_1=.80968,\\
 \|\partial_XP\|\le d_P=1.16677,\quad\|\partial_X^2V\|\le d_{XX}=1.11688,\quad
 \|D_G V\|\le d_V=.52320 .
 \end{gathered}
\]
全高斯梯度记 $D_G$。另存在正交噪声的偶函数 $0\le Z\le M=1.5$，满足
\[
 \|Y_*-Z\|\le e=.064906,\quad |\mathbb E(Y_*-Z)|\le e_m=.000416,\quad
 \mathbb E ZY_*-\mathbb E Z^2/2\ge\gamma=.242264.
\]

取 $0<r\le1/450$ 作为计算范围。令 $u=X+rT|u|,\ \mu R=\mathbb E|u|$，在实际解上选 $\sigma=\operatorname{sgn}u$，零点可取任一符号。置 $\delta=\sigma-S,\ \mathcal C=\{\delta\ne0\}$，
\[
 U=(u-X)/r,\quad D=(|u|-|X|)/r,\quad E=U-Y=rTD,\quad W=(I-rT\sigma)^{-1}U.
\]
把 $\sigma$ 固定，令 $f_\sigma(b)=\mu^{-1}\langle \sigma,(I-bT\sigma)^{-1}X\rangle$。由比较式 $R(b)\ge f_\sigma(b)$，在 $b=r$ 取等。只对这条解析支求导，由 $W=Y+rTD+rT\sigma W$ 得
\[
 \mu f_\sigma'(r)=\langle\sigma,W\rangle
 =\langle\delta,Y\rangle+r\langle T^*\sigma,D+\sigma W\rangle.
\]
写 $w=y/(1-qr),\ w'=w/(1-qr),\ \eta=rqw,\ \lambda_*=rq(2w+w')$，则
$\|D\|\le\|U\|\le w,\ \|E\|\le\eta,\ \|W\|\le w',\ \|E\|+\|W-Y\|\le\lambda_*$。
逐点有
\[
 |D-SY|\le|E|+2\mathbf1_{\mathcal C}|Y|,\qquad
 |\sigma W-SY|\le |W-Y|+2\mathbf1_{\mathcal C}|Y|.
\]
第一式只需核对变号处。这时 $x=|X|/r,\ a=\sigma Y,\ b=\sigma E$ 满足 $a+b\ge x$，$D-SY=b+2(a-x)$。若 $a<x$ 则绝对值至多 $|b|$，否则以 $|a|$ 控制 $|a-x|$。第二式直接相减。

## 二　小带集中

令 $\mathcal B_a=\{|X|\le a\}$，
\[
 H(a)=\sqrt{\mu a}\left(a\sqrt{(1+v_1^2)/3}+d_{XX}a^{3/2}/\sqrt{12\mu}\right).
\]
则 $\|\mathbf1_{\mathcal B_a}(Y-Y_*)\|\le H(a)$。事实上写
$Y(g)=Y_*+gV_1-|g|+D_2(g)$，$V_1=\partial_XV(0)$ 在正交噪声下为奇。令 $b_g=e^{-g^2/2}$，由 P 式 (10) 的纤维 Cauchy 法，
\[
 \|\sqrt{b_g}D_2(g)\|\le d_{XX}|g|^{3/2}/\sqrt{3\mu},\qquad
 \|\sqrt{b_g}(P(g)-P(0))\|\le d_P\sqrt{|g|/\mu}.
\]
把余项和线性部分按 Minkowski 积分即可。

还需要 $\|\mathbf1_{\mathcal B_a} T(SY)\|\le T_a$。先在 P 第九节的 12 个截断 $i$，用其 $\|\Pi_{\le i}SY\|$ 下界 $L_i$，取平方尾 $t_i=y^2-L_i^2$。再加入 $i=2^j-1$，$9\le j\le26$，令 $l=(i-1)/2$ 并取
\[
 t_i=\left(d_V/\sqrt{i+2}+\mu\alpha/[\pi(l+1/2)]^{1/4}\right)^2.
\]
这里采用的十二个低阶输入为

| 阶数 $i$ | 下界 $L_i$ | 阶数 $i$ | 下界 $L_i$ |
|---:|---:|---:|---:|
| 1 | .37776 | 23 | .52786 |
| 3 | .44923 | 31 | .53428 |
| 5 | .47587 | 47 | .54176 |
| 7 | .49065 | 63 | .54616 |
| 11 | .50732 | 95 | .55133 |
| 15 | .51686 | 127 | .55439 |

因为 $SY=SV-X$，在 $n=2k+1>i$ 将 P 第七节的半轴分部积分施于 $V$ 本身。正则向量的平方按 $n$ 加权求和至多 $d_V^2$，跳跃向量在该阶的平方至多 $\mu^2\alpha^2 b_k/n$，$b_k=4^{-k}\binom{2k}k$。用 $b_k\le1/\sqrt{\pi k}$，中点积分从 $l+1/2$ 开始得上界。

单位向量 $F$ 支在 $\mathcal B_a$ 上时，$\|\Pi_{\le i}F\|^2\le c_i(a)=\min(1,\mu a e^{a^2/2}(2l+1)b_l)$，高阶可用 Wallis 上界替换 $b_l$。这是 P 式 (17) 的成对估计加 $\sum_{k=0}^l b_k=(2l+1)b_l$。给由各截断划分的阶数块选正的非递增权 $w_i$，含最后的 $w_\infty$。$w_{i+}$ 是下一个权，$w_1$ 是首权。取
\[
 H_a'=\min\left(y,\sqrt{\left[\frac{y^2}{w_1}+\sum_i t_i
  \left(\frac1{w_{i+}}-\frac1{w_i}\right)\right]
 \left[w_\infty+\sum_i c_i(a)(w_i-w_{i+})\right]}\right),\quad
 T_a=\min(qy,H_a'/\sqrt2+(\alpha\sqrt{\mu a}+H(a))/2).
\]
对 $\langle F,J(SY)\rangle$ 在 $F$ 侧取 $w_i$，在 $SY$ 侧取倒数，分部求和并用 $\|J\|=\sqrt2$，得带上范数至多 $\sqrt2 H_a'$。再用 $T=(J-I)/2$ 即得。程序将权取为显式整数并检查单调性，无需证明搜索方法最优。

## 三　变号事件及带内的两个矩

令 $h=4,\ \mathcal C_o=\mathcal C\cap\{|X|>hr\}$。上标负号表示对全部噪声反号。记 $d(a,b)=1-a-b-r$。$\mathcal C,\mathcal C_o,\mathcal C\cap\mathcal C^-,\mathcal C_o\cap\mathcal C_o^-$ 的概率依次有以下上界
\[
 \begin{split}
 P_c&=\frac{\mu r\alpha}{d(a,b)}+\left(\frac{2r d_V}{a}\right)^2+
        \frac{3\mu}2\left(\frac{2(r\eta/b)^2}\mu\right)^{1/3},\quad (a,b)=(.12,.1),\\
 P_o&=\frac{\mu r e^2}{4d(a,b)(h d(a,b)-M)}+
        \left(\frac{2r d_V}a\right)^2+\left(\frac{\eta}{bh}\right)^2,\quad(a,b)=(.195,.1),\\
 P_b&=\frac{3\mu}2\left(\frac{2(r\eta)^2}\mu\right)^{1/3},\qquad
 P_{bo}=(\eta/h)^2 .
 \end{split}
\]
变号处有 $|X|\le r|U|$。沿 $tX$ 积分导数，以正态密度比至多 $1/t$ 控制平方范数，得 $\|(V(X)-Y_*)/X\|\le\int_0^1 t^{-1/2}d_V\,dt=2d_V$。除去 $r|V(X)-Y_*|\ge a|X|$ 或 $r|E|\ge b|X|$ 的情形，变号要求 $d(a,b)|X|\le r|Y_*|$。前者用 Chebyshev，后者最小化 $\mu u+(r\eta/b)^2/u^2$，外带可直接用 $(\eta/(bh))^2$。主项用 $Y_*$ 与 $X$ 独立，外带另用
$(v-H)_+\le(v-M)_+^2/[4(H-M)]$（$H>M$）及 $(|Y_*|-M)_+\le|Y_*-Z|$。同时反号时 $Y$ 不变、$X$ 换号，两次都发生变号则 $2|X|\le r(|E|+|E^-|)$，同理得到最后两式。

为控制远尾，令 $m=52,\ z=43,\ s_0=2/3$。热积分在 $s\le s_0$ 处用输入正态的 48 阶范数，在 $s>s_0$ 时减去原点的值。热核坐标 $\theta=|x|^2/(4(1-s))$ 的分布为形状 $3/2$、速率 1 的 Gamma，拉普拉斯乘子为 $(\theta-3/2)/(1-s)$。后半段用正态增量方差界 $2(1-e^{-|x|^2/(8s)})\le(1-s)\theta/s$。分别积分 $\mathbb E|\theta-3/2|$ 和 $\mathbb E|\theta-3/2|\sqrt\theta$，时间前段精确积分，后段以弦控制 $s^{-5/4}$，得
\[
 \|Y\|_{48}\le K(47!!)^{1/48},\quad
 K=\frac{2(3/2)^{3/2}e^{-3/2}}{\Gamma(3/2)}
 \,2(\operatorname{arctanh}s_0^{1/4}+\arctan s_0^{1/4})
 +\frac{7e^{-3/2}-1/2}{\Gamma(3/2)}2\sqrt{1-s_0}(1+(s_0^{-5/4}-1)/3)<5.808.
\]
在 $|X|>mr$ 变号且 $|Y|\le z$ 时必有 $|E|>m-z$，故 $\|\mathbf1_{\mathcal C\setminus\mathcal B_{mr}}Y\|\le O_*=z(K/z)^{24}\sqrt{47!!}+\eta z/(m-z)$。

把 $x=|X|/r\in[0,m]$ 分成 208 个长 $1/4$ 的区间 $[u,v]$，逐段令 $a=rv$，
\[
 g=\sqrt{1+p_0^2}+d_P\sqrt{a/\mu},\quad L_a=d_{XX}a^{3/2}/\sqrt{3\mu},\quad
 f=\begin{cases}
 \alpha+L_a,&u<2,\\
 \frac{u}{u-M}\left(\sqrt{e^2+2e_m a+(1+v_1^2)a^2}+L_a\right),&u\ge2.
 \end{cases}
\]
由前述切片估计及 $\mathbb E P(0)=0$，$\sqrt{b_X}(P-S)$ 的条件范数至多 $g$。当 $u<2$，线性近似的平方范数至多 $\alpha^2-2|X|\mathbb E Y_*+(1+v_1^2)|X|^2\le\alpha^2$。当 $u\ge2$，变号处有 $x\le|Y|+|E|$，所以 $\mathbf1_{\mathcal C}|Y|\le u|Y-Z|/(u-M)+3|E|$。由 $V_1$ 与 $Y_*-Z$ 及常数正交，两种情形的第一项加权条件范数均至多 $f$。积分得
\[
 \begin{split}
 \|\mathbf1_\mathcal C Y\|&\le Y_c=\left(\mu r\sum f^2/4\right)^{1/2}+3\eta+O_*,\\
 \mathbb E[\mathbf1_\mathcal C |P-S|\,|Y|]&\le P_c'=\mu r\sum f g/4+
     3\eta\sqrt{\mu mr}\max g+p_*O_* .
 \end{split}
\]

## 四　用加权损失控制该变号却未变号的区域

设 $\tau=17/8,\ a=\tau r,\ k=\tau^2/(6(\tau-M))$，
\[
 \begin{split}
 \xi&=H(a)/\sqrt2+r(T_a/\sqrt2+q(\eta+2Y_c)),\quad L=T_{hr}+q(\eta+2Y_c),\\
 E_0&=(k-1)e^2+a^2 A_++2\sqrt{\mu r\alpha/2}\,H(a)/(\sqrt2\mu r),\\
 E_1&=3\left(\frac{2\xi^2}{\mu r}\frac{\alpha^3}{9}\right)^{1/3},\quad
 E_2=3\left(\frac{rL^2}{4\mu}\right)^{2/3}+\frac{\eta^2}{2h\mu r}.
 \end{split}
\]
主项满足 $\langle\delta,Y\rangle/(\mu r)\ge2\gamma-E_0-E_1-E_2$。证明分三步。

首先令 $v=|Y_*|$，考虑 $\mathcal A=\{X Y_*<0,\ |X|/r<\min(\tau,v)\}$。其上
$\delta Y\ge2v-2v\mathbf1_{\mathcal C^c}-2|Y-Y_*|$。首个理想项的归一化积分至少为 $\mathbb E[v\min(v,\tau)]-a^2A_+$。直接最大化商得 $v(v-\tau)_+\le k(v-M)_+^2$，所以 $\mathbb E[v\min(v,\tau)]\ge2\gamma-(k-1)e^2$。全噪声反号保持 $Y_*$，改变 $X$ 符号，故 $\mathcal A$ 与其反射在 $\mathcal B_a$ 上互斥。任一全局奇或偶的量在 $\mathcal A$ 的范数至多为带上范数的 $1/\sqrt2$。再用 $\mathbb P(\mathcal A)\le\mu r\alpha/2$，得到 $E_0$。

其次 $\|\mathbf1_{\mathcal A}(U-Y_*)\|\le\xi$。用 $U-Y_*=Y-Y_*+rT(SY)+rT(D-SY)$，前两项有上述反射因子，末项用 $\|D-SY\|\le\eta+2Y_c$。在 $\mathcal A\setminus\mathcal C$ 上 $|U-Y_*|\ge v-|X|/r$。所以任意 $b>0$ 均有
\[
 \mathbb E[\mathbf1_{\mathcal A\setminus\mathcal C}v]\le b\xi^2+
 \frac{\mu r}2\mathbb E\int_0^v(v-b(v-x)^2)_+dx
 \le b\xi^2+\frac{\mu r\alpha^{3/2}}{3\sqrt b}.
\]
乘以 $2/(\mu r)$ 并对 $b$ 最小化得到 $E_1$。

最后，$\delta Y<0$ 时 $|E|\ge |Y|+|X|/r$。在 $\mathcal B_{hr}$ 上 $\|\mathbf1_{\mathcal B_{hr}}E\|\le r L$。用 $\sup_{v\ge0}(v-b(v+x)^2)_+=(1/(4b)-x)_+$，负项归一化后至多 $2br L^2/\mu+1/(16b^2)$，最小化给 $E_2$ 首项。外带上负贡献时 $4h|Y|\le |E|^2$，给最后一项。按全部负贡献支付已覆盖 $\mathcal A$ 外的损失。

## 五　斜率汇总和割线结论

取
\[
 \begin{split}
 E_3&=(4P_c'+p_*\lambda_*)/\mu,\\
 E_4&=\frac4\mu\left(\sqrt{(P_c+P_b)/2}\,T_{hr}+
                  \sqrt{(P_o+P_{bo})/2}\,q y\right),\\
 E_5&=2q\sqrt{P_c}(4Y_c+\lambda_*)/\mu.
 \end{split}
\]
展开 $T^*\sigma=T^*S+T^*\delta$。$T^*S=P-S$ 与 $2SY$ 配对给 $2\mu B$，其余用第一节的两个逐点式及第三节两矩得 $E_3$。因为 $T(SY)$ 为奇，只有 $\delta$ 的奇部 $-S(\mathbf1_\mathcal C+\mathbf1_{\mathcal C^-})$ 贡献，其总平方范数和外带平方范数至多为 $2(P_c+P_b),2(P_o+P_{bo})$。因而 $2\langle\delta,T(SY)\rangle/\mu$ 的绝对值至多 $E_4$。最后配对残项由 $\|\delta\|\le2\sqrt{P_c}$ 给 $E_5$。合并有
\[
 \frac{f_\sigma'(r)}{r}\ge2(\gamma+B_-)-\sum_{i=0}^5 E_i,\qquad
 \frac{R_{\rm LC}'(r)}r\le\frac5{16}+\frac{21}{128}\left[(1-r^2)^{-2}-1\right].
\]
后式用 $R_{\rm LC}^2$ 二项展开，其 $r^2$ 系数为 $5/16$，其余高阶正系数不超过 $21/128$。将小带权重固定在右端点，六项均非负不减，其中 $H(\tau r)/r^{3/2}$、$\xi/r$ 和 $\eta/r$ 非减，故各除法合法并覆盖整个区间。

| 上限 | $f_\sigma'(r)/r$ 下界，采用旧矩形 | 下界，无需旧矩形 | $R_{\rm LC}'(r)/r$ 上界 |
|---|---:|---:|---:|
| $1/10000$ | .335189 | .330907 | .312501 |
| $1/5000$ | .319684 | .315402 | .312501 |
| $1/4500$ | .316371 | .312089 | .312501 |
| $1/4000$ | .312270 | .307988 | .312501 |
| $1/2000$ | .276263 | .271981 | .312501 |
| $1/1000$ | .203238 | .198956 | .312501 |
| $1/500$ | .034668 | .030386 | .312502 |
| $1/450$ | −.008468 | −.012750 | .312502 |

相减 $u$ 的方程并利用 $q|r|<1$，得局部 $L^2$ Lipschitz 连续性，所以 $R$ 绝对连续。在 $R$ 可导处，$R-f_\sigma$ 在该处取极小值，得到 $R'=f_\sigma'$。对这个几乎处处的下界积分即得开头的严格割线界。若另有 $\mathbb P(u_r=0)=0$，还可得该点普通导数的存在性。将 $u_r+hW$ 代进绝对值非线性，固定方向的误差由支配收敛为 $o(h)$，再以压缩界吸收误差。

本估计到 $1/4000$ 不能保证超额增长，到 $1/450$ 也不能保证振幅增长。这些失败不能说明实际斜率变号。

## 复算

Python 3.12 和 python-flint 0.9.0。保留断言，运行 **python -B -X utf8 slope_certificate.py**。脚本使用 192 位 Arb，打印试取的整数权和各项上界，在端点处逐项向上舍入到百万分之一，随后用整数相减。程序本身不读取原始目录。重新构造采用的高斯输入请另跑投影工作稿的 **verify.py**。英文稿可用 **pdflatex -no-shell-escape AB-slope-windows.tex** 连续排版两遍。旧稿公式改写沿用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

另有 [排印和舍入核对程序](check_slope_paper.py) 及[核对日志](slope-paper.log)。安装 PyMuPDF 后运行 **python -B -X utf8 check_slope_paper.py**，它按有理数核对随附 slope.log 的逐项向上舍入、整数减法和式 (18)，并核对中英文表格与 PDF。可追加一个参数，传入投影工作稿的 certificate.log 文件路径，另核对 27 个外部输入的舍入方向。随附核对日志包含此步骤。程序不检查解析证明。
