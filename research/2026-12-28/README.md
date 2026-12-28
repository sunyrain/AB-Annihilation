# 三维 AB 湮灭振幅的有限对比证书

2026 年 12 月 28 日工作稿 · Jiangjie Qiu · 尚待独立数学审读

- [中文增补与证明](三维有限对比增补.md)
- [English preprint PDF](AB-projection-addendum.pdf) · [LaTeX source](AB-projection-addendum.tex) · [English Markdown](Finite-Contrast.md)
- [全链区间计算日志](certificate.log) · [物理时间独立抽核](physical.log)

**一至三维局部强凸性与单点分布**　[21 页英文工作稿](curvature/Local-Curvature.pdf) · [中文导读与复算](curvature/README.md)。振幅与单次热平均基准的超额在等扩散附近都强凸，尚无定量半径。任意正扩散率下，连续极限电荷的单点分布与 Lebesgue 测度等价。等扩散处密度的一阶响应在每个有限 $L^p$ 中收敛，零点跳幅为 $\sqrt{2/\pi}$。

**慢相占比与质量**　[一维阈值指数](slow-power/Slow-Phase-Exponent.pdf) · [中文导读和复算](slow-power/README.md)。固定连续极限后令慢速 $\lambda\downarrow0$。一维慢相占比为 $\lambda^{1/8+o(1)}$，但超过固定正阈值的概率为 $\lambda^{1/4+o(1)}$。稿中给出两者之间的阈值公式和一至三维的固定正矩指数。二、三维精确符号指数仍开放。

**四维入口唯一性**　[英文工作稿，31 页](critical/Seven-Thirds.pdf) · [中文导读与区间复算](critical/README.md)。在主稿粒子极限和共同白噪声表示下，把全部有限正强度的扩散率比范围从 2 推至 $7/3$。涵盖各固定偏置，平衡时每一物种满足 $t\rho(t)\to c_4>1/k_*$。更高比值的一般强度仍未解决。

**几何平均归一化**　[英文 PDF](geometric/Geometric-Contrast.pdf) · [中文导读](geometric/Proof.zh-CN.md) · [复算](geometric/README.md)。新稿用两级投影和 29 个闭区间把正差推至 $2/25$，并给出常数参考扩散率与常数移项这一族的最优性和适用上限。小区间内仍可用原来的较强余量。

**局部单调性另稿**　[英文 PDF](response/AB-slope-windows.pdf) · [中文证明与复算](response/README.md)。$R$ 在 $[0,1/500]$ 上严格递增，$R-R_{\rm LC}$ 在 $[0,1/5000]$ 上严格递增，采用 v2 的混合积分数值时可延至 $1/4500$。下表列的是超额的符号与大小，未把单调性延至 $1/25$。

## 结论

设 $r=(D_A-D_B)/(D_A+D_B)$，$R$ 为三维振幅与平均扩散率等速振幅之比。$\Delta=(R-R_{\rm LC})/r^2$。以下每一行都覆盖整个去零区间，包含上端点。适用前提分别见各稿第一节。

| 所依赖的数值证据 | 区间 | $\Delta$ 严格下界 | 扩散率之比较大值除以较小值 |
|---|---|---:|---:|
| [新稿的两级投影](geometric/README.md)，不用 v2 数值小矩形 | $0<\lvert r\rvert\le 2/25$ | 0.0001 | 至多 27/23 |
| 采用 v2 附录 C 已算出的小矩形 | $0<\lvert r\rvert\le 1/25$ | 0.00016 | 至多 13/12 |
| 不采用该小矩形，直接包围 | $0<\lvert r\rvert\le 1/27$ | 0.00047 | 至多 14/13 |
| 采用 v2 小矩形，在旧补证的端点比较 | $0<\lvert r\rvert\le 1/57$ | 0.01547 | 至多 29/28 |

12 月 27 日在 $1/57$ 的下界为 0.00019。第一份增补把可证半径扩大为原来的 $57/25=2.28$ 倍。文中 $1/25$ 行的最终有理下界为 $103/625000$。采用小矩形时，二次项为 $.179925<\kappa<.183116$，其中 $.243941<A<.245027$，$-.064016<B<-.061911$。有限区间由直接不等式证明，与二次渐近展开的余项无关。

## 本稿新增的数学内容

1. 通过 Fourier 高斯倾斜、集体与相对坐标的径向分解、容斥，在正向场和伴随场中同时保留总 Wiener 阶至 1024、空间 Fourier–Hermite 次数至 44、正交因子数至 12 的系数内积。只需一维矩和有限 Gram 矩阵。未保留量由各阶剩余平方范数和解析幂尾控制。
2. 从所得零切片选取二阶正交试探，借调和分块得到整个二次型的矩母函数。指数倾斜与三重特征值给截断误差。
3. 用共同的抛物权把正向二阶位移和伴随一阶位移合成导数差。对跨零带的奇部做条件中心化，对移位算子 $JJ^*-I$ 只支付正部，并用低阶能量限制带上集中。这些步骤降低了有限对比下的误差。

## 复算

本机验证版本为 Python 3.12.10、python-flint 0.9.0，主计算用 384 位 Arb。将主计算的四个 Python 文件与独立物理抽核脚本放在同一目录。无需联网运行，无需原项目检出，无需缓存或其他数据文件。环境若未装依赖，可先运行下列第一条命令。保留 Python 断言。

~~~sh
python -m pip install python-flint==0.9.0
python -B -X utf8 -u verify.py
python -B -X utf8 -u check_physical.py
python -B -X utf8 verify.py --budget
~~~

- [verify.py](verify.py) 无参数时，从求积误差证明到正交投影、导数、迹、二次型、全区间比较和最终有理数均重新运行。单核运行，本机主投影约 100 秒，内存约数 GB，其他机器耗时会不同。日志每行的实际数值由区间字符串给出，末次有理舍入由程序在完整精度内执行。
- 单独使用 **--budget** 只检验论文中给出的向外舍入常数和端点代数。打印的最后两列是 $\Delta$ 下界的百万分之一单位，分别采用和绕过小矩形。
- [rank_projection.py](rank_projection.py) 给椭圆、求积、矩递推和 Gram 构造。[trace_mixed.py](trace_mixed.py) 处理混合矩形、迹、尾界和导数。[trial_blocks.py](trial_blocks.py) 处理二次型和截断。以 **verify.py** 固定参数为正式证书，分模块测试时可用较小的样例参数。
- [check_physical.py](check_physical.py) 用独立的物理时间二重积分、整数多项式半轴积分抽核。此抽核只覆盖小阶次，不替代全阶包围。检查时还保留了一个会使错误上界失效的例子。

## 论文和核对

英文 PDF 共 15 页，正文含 25 个编号公式。第 14 页列出端点预算，第 15 页说明独立物理时间抽核与署名披露。可在本目录执行下列命令重排英文稿。建议在副本内构建，以保留原 PDF。

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error AB-projection-addendum.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error AB-projection-addendum.tex
~~~

可选的 [check_paper.py](check_paper.py) 使用 PyMuPDF 1.28.0，独立于主计算。原版文件全放在同一目录时执行 **python -B -X utf8 check_paper.py**，即可核查 70 个向外取界、12 个投影截断和端点表 108 项，逐行核对中英文稿、TeX、PDF 与日志并复核有理数。[论文数字核对日志](paper-check.log)只说明报告与证书的一致性。数学前提和推导仍需审读。

## 独立抽核原理

令 $n$ 为正偶阶、$m$ 为正奇阶，直接取正向物理时间 $s=x^4$，伴随物理时间 $t=y^{-4}$，$z=y^4$。对两个热场张量留 $\ell$ 个公共位置，其余位置与 $X$ 配对。记
\[
 a=(n-\ell)/(1+s),\quad b=(m-\ell)/(1+z),\quad c=\ell/(1+sz),\quad
 k=ab+c(a+zb),
\]
\[
 D=1+(a+zc)(1-s)+(b+c)(1-z)+k(1-s)(1-z),\qquad
 f(x)=\frac{2\sqrt2 x^3}{(1+x^4)^{3/2}}.
\]
两个拉普拉斯等于对相应热时长求混合偏导。先用热核卷积高斯协方差，得到行列式因子 $D^{-3/2}$。在代入时长前把 $1-s,1-z$ 看作独立变量，两次求导并用 $(a+zc)(b+c)-k=zc^2$。正向和伴随时间权与换元共同给出 16 倍，于是完整空间阶的第 $\ell$ 项为
\[
 \int_0^1\!\int_0^1
 12 f(x)^{n-\ell} f(y)^{m-\ell} f(xy)^\ell
 \frac{3kD+5zc^2}{D^{7/2}}\,dx\,dy .
\]
$\ell=0$ 时为两个单积分之积。按正文式 (4) 容斥，加回 $a_na_m\sqrt{\binom nk\binom mk}$（这里 $k$ 改指正交次数）与有限阶结果比较，允许偏差不超过 $\sqrt{r_nr_m}$。抽核六个非零混合块，涉及 $(2,1),(2,3),(4,3)$，最大实算偏差小于 $4.22\times10^{-7}$，全部在逐项余量内。

每个变量用 400 点 Gauss–Legendre。对单个变量的参数 $11/10$ 椭圆，另一个变量固定在实区间，程序用矩形细分验证 $\Re D>1/4$、$\lvert c\rvert<8$、$\lvert k\rvert<240$ 和各分母的正实部。两个方向逐次误差相加，统一上界小于 $10^{-15}$。另用整数 Hermite 多项式展开直接算 625 个符号矩阵元。带上集中界须保留 $e^{(rM)^2/2}$ 修正，若去掉则最低奇截断 $i=1$ 在 $x=1/20$ 已有 $e^{-x^2/2}(1+x^2)>1$。正式式 (22) 与程序均保留修正。

## 研究边界和署名

[原 v2 主稿](https://doi.org/10.5281/zenodo.25314881)的粒子极限、振幅归一化和系数表示，以及 [v3 增补](https://doi.org/10.5281/zenodo.25628189)的算子与可测乘子比较是命题的解析前提。小矩形在第一种计算中是具名的旧数值输入，第二种计算不需要这个数值。脚本复核新积分和端点不等式，不认证旧文的解析证明。$1/24$ 及不用小矩形时的 $1/26$ 已使本估计的下界变负，这不能判定真实差值的符号。尚无全对比结论。

OpenAI Codex 协助推导、代码、核算与排版。数学审读待定。旧公式和程序的改写沿用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
