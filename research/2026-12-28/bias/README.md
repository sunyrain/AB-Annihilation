# 四维临界 A+B 的偏置迁移和单物种局部响应

Jiangjie Qiu，2026 年 12 月 28 日。独立研究工作稿，数学证明待独立审读。OpenAI Codex 协助推导、核算、代码和排版。论文采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

[29 页英文论文](Bias-Transfer.pdf) · [LaTeX 源文件](Bias-Transfer.tex) · [核验脚本](verify_bias.py) · [预期输出](verify_bias.log)

## 模型和适用范围

以 [主稿 v3](https://doi.org/10.5281/zenodo.25628189) 的四维粒子系统为参考。初始两物种计数对逐格独立同分布，参考单点律为 $\mu$。令 $\xi=A_0-B_0$，要求 $\mathbb E_\mu\xi=0$、$v=\mathbb E_\mu\xi^2>0$、$\mathbb E_\mu(A_0+B_0)^2<\infty$。若瞬时反应，采用初始抵消后的计数。固定两个正扩散率及有限正反应率或瞬时反应规则。任意固定有限扩散比和正有限强度均可。

允许各格点独立改用 $(1+N^{-2}\ell_{N,z})\mu$，要求 $\ell_{N,z}$ 关于 $\mu$ 均值为零且一致有界。空间轮廓 $h_N$ 在格点 $z/N$ 对应的小立方体上等于 $\mathbb E_\mu(\xi\ell_{N,z})$。此类改动可以覆盖整个空间，也可以在格距尺度振荡。

## 三个结论

1. **定理 1，粒子子列之间的可逆迁移。** 若参考子列极限是同一白噪声上的映射 $U(W)$，且 $h_N$ 弱星收敛到 $h$，改动后同一子列极限为
   $$\mathsf T_h U=\lim_{R\to\infty}U(W+h\mathbf1_{B(0,R)}/\sqrt v).$$
   正时间紧时空柱内在任意固定光滑阶的所有有限概率矩中收敛。场的初始电荷为 $\sqrt v\,W+h$。非恒定轮廓不要求平稳性。两次迁移相加，逆操作为 $\mathsf T_{-h}$。全序列改动后的路径收敛等价于参考路径收敛且 $h_N$ 弱星收敛。特别地，以公平正负号为同一参考初始化时，平衡收敛、某一个固定有限临界偏置收敛、全部固定有限临界偏置收敛三者等价。原有任意两种同方差初态之间的等价性不在此结论内。
2. **定理 2，候选差的早期尺度保留。** 两个候选在共同白噪声上的差记为 $Z$，共同迁移后记为 $Z^h$。设 $d_T(F)=\sup_{0<t\le T,x}(t/T)^{1/8}t\|F(t,x)\|_{L^2(\mathbb P)}$。当 $T\|h\|_\infty\le H$，有
   $$d_T(Z^h-Z)\le C_H T\|h\|_\infty d_T(Z),\qquad C_H^{-1}d_T(Z)\le d_T(Z^h)\le C_H d_T(Z).$$
   若存在不同候选，任意固定有界偏置下 $d_T(Z^h)/d_T(Z)\to1$。所以即使取很大的固定偏置，也不能单靠该偏置排除入口差距。对偏置与时间乘积无界的联合极限没有统一结论。
3. **定理 3，单物种的一项固定均值。** 任取一个物种、一个非零非负光滑紧支测试 $f$ 和任意小的固定正数 $c$。存在有限个由有理端点盒拼成的初始图案 $E_j$，各图案内都用同一个强度 $c$ 的单点微扰，外部保持原律。仅需每个实验的 $\mathbb E_j X_N^i(1)(f)$ 分别收敛，便等价于参考系统的完整路径收敛。式 (30) 还给出只在平衡系统上观测初始局部电荷和最终一个物种的等价判据。图案清单与个数由紧性证明存在。没有确定数值清单，也未证明所需标量收敛。

## 关键核查点

- 第 5–14 节。有限盒似然比的极限可能含额外高斯分量。因参考路径关于初始电荷可测，此独立分量从路径边缘律中消失。盒外通过单粒子载流子位移估计控制，不对整个无限空间假设绝对连续。第 14 节补充公平符号在有界偏置区间的共同耦合和网格一致近似。
- 第 15–21 节。用四组场的真实同反应系数，精确写出平移前后两个候选差之差的源项。正时间带上的加权伴随估计和单盒低值界共同移除初始端点，取得相对于候选差大小的线性代价。
- 第 22–26 节。固定振幅的初始二值图案通过细分填充逼近任意比例，实高斯权和三角函数权各自生成稠密测试。归一化差的强紧性压缩为有限张图案。平衡子列族在固定重标下封闭，因而只需观察同一时间的均值，未假设每个候选单独具备自相似性。

定理 1 依赖 v3 及 [Critical-Bands](https://github.com/sunyrain/AB-Annihilation/blob/8a9a863c5eef931ae6c73a5c25a028e3b077f60d/research/Critical-Bands.tex) 的固定扩散比前提。定理 2 还用 [Sharp-Energy](https://github.com/sunyrain/AB-Annihilation/blob/9b73d7ceec7fb5cefac335fc04c43355223bfb0f/research/2026-12-28/sharp-energy/Sharp-Energy.tex) 和 [Dyadic-Damping](https://github.com/sunyrain/AB-Annihilation/blob/a04f9774e4620673a41185b5db0be1b38ea98525/research/2026-12-28/dyadic/Dyadic-Damping.tex)。有限图案归约使用 [Finite-Snapshots](https://github.com/sunyrain/AB-Annihilation/blob/d1200e3d36b9442e430649dcc923dfe8d88b762c/research/2026-12-28/snapshots/Finite-Snapshots.tex) 第 5–10 节强紧性。依赖的预印本本身仍需审查。

## 复算

在本目录使用 Python 3.10 或更新版本，无需第三方库。重建 PDF 需要常见 LaTeX 数学宏包及 Latin Modern 字体。

~~~text
python -I -B verify_bias.py
pdflatex -interaction=nonstopmode -halt-on-error Bias-Transfer.tex
pdflatex -interaction=nonstopmode -halt-on-error Bias-Transfer.tex
~~~

有理数和稀疏多项式核对四场源、伴随符号及强制项，另以 625 组有理微扰检查似然、剩余方差和耦合，以 729 种填充比例检查高斯特征函数中的额外因子，以 289 组时间尺度检查归一化。程序没有验证无穷体积、空间紧性、初始奇点及有限观测清单的存在性。
