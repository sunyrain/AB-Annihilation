# 四维临界 A+B 的有限观测判据

Jiangjie Qiu，2026 年 12 月 28 日。英文研究工作稿，数学证明尚待独立审读。OpenAI Codex 协助推导、核算、代码和排版。论文采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

[25 页英文论文](Finite-Snapshots.pdf) · [LaTeX 源文件](Finite-Snapshots.tex) · [精确核验脚本](verify_snapshots.py) · [预期输出](verify_snapshots.log)

## 结果与边界

在四维临界粒子模型中固定两个正扩散率、严格正的电荷方差系数和临界偏置，平衡也可。任意固定有限扩散比 $K\ge1$ 和正有限强度 $\sigma$ 均适用。全文比较的是 [主稿 v3](https://doi.org/10.5281/zenodo.25628189) 所述子列极限及满足文中统一前提的场。没有解决所有参数下的唯一性。

**定理 1 和第 16 节** 把完整路径收敛归约成同一时刻的有限项标量收敛。任取一个正时间 $t_0$ 和一个非空开球，存在有限对支撑在球内的光滑非负测试函数 $(f_j,g_j)$，原粒子路径依分布收敛当且仅当以下有限个数列分别收敛。

$$
\mathbb E\exp[-X_N^A(t_0)(f_j)-X_N^B(t_0)(g_j)].
$$

这里 $X_N^i=N^{-2}\sum_x i_{N^2t_0}(x)\delta_{x/N}$。只用各个子列自身的单时刻边缘律，观测时无需共同噪声或早期轨迹。设归一化历史以式 (3) 为距离，其闭包的上盒维数为 $D_*<\infty$。按第 14 节所列分布独立抽取 $m>2D_*$ 对测试函数几乎必定同时区分所有候选。证明不提供 $D_*$ 的数值和一份通过验收的具体探针清单，也未证明各项粒子期望收敛。

**定理 2** 给出双向定量控制。对共同偏置，适当固定有限个单时刻拉普拉斯期望后，在二进时间 $2^{-j}$ 观察扩散尺度重标的值，两候选这些期望差乘 $2^{-j/8}$ 后的上确界与共同白噪声下的整个加权历史距离等价。定量版测试函数允许支撑于某个足够大的紧集。若入口在二进缩放下逐个不变，则只需时间一就有双向 Lipschitz 比较。一般情形定理 1 的单时刻逆映射只有一致连续结论。

## 证明主线与重点审读处

1. 第 5–9 节。归一化距离 $\lambda$ 可趋于零。对两候选用各自真实反应率写出高斯梯度对应的切换伴随。其差的源项恰为 $(-B,A)^\mathsf T h^{(2)}$，其中 $A,B$ 是密度差，$h^{(2)}$ 是第二套伴随的两状态差。小时间层 $r$ 上，相对局域化和单盒负矩给出 $O(\lambda r^{-1/8-\varepsilon})$ 的源项范数。时间长度再给 $r^{1/2}$，得到任意 $\beta<3/4$ 的相对高斯梯度空间 $H^\beta$ 控制。因而归一化差在原白噪声空间强紧，不会在弱极限中产生额外随机性。
2. 第 10–15 节。加权旧历史收缩，与近期差值的强紧性合用，推出有限上盒维数。用正时间的空间解析性、反向唯一性和初始电荷迹，从单时刻局部场的分布恢复共同噪声映射。随机测试函数的解析参数可在多重零点处降低一个求导阶数后分层，覆盖数与独立小区间概率相乘得到有限分离。
3. 第 17–22 节。若定量下界失败，则选出归一化差不小的时段，抽出非零割线或切向极限。切向方向在所有早期拉普拉斯测试下的一阶变分若为零，可先取较早的场预测后续观测，再乘早期电荷的傅里叶因子。归一化电荷差的初迹误差为 $O(u^{7/8})$。令 $u\downarrow0$ 后，切向量对整个初始白噪声的条件期望为零。它本身在该白噪声上可测，矛盾。

依赖 v3 定理 7、9、(40)、(U2)–(U5) 和 [Critical-Bands](https://github.com/sunyrain/AB-Annihilation/blob/8a9a863c5eef931ae6c73a5c25a028e3b077f60d/research/Critical-Bands.tex) 的固定比值说明。第 5 节调用 [Sharp-Energy](https://github.com/sunyrain/AB-Annihilation/blob/9b73d7ceec7fb5cefac335fc04c43355223bfb0f/research/2026-12-28/sharp-energy/Sharp-Energy.tex) 第 14–18 节相对估计和 [Dyadic-Damping](https://github.com/sunyrain/AB-Annihilation/blob/a04f9774e4620673a41185b5db0be1b38ea98525/research/2026-12-28/dyadic/Dyadic-Damping.tex) 第 4–8 节单盒下尾。所依赖的工作稿本身也需要数学审阅。

## 独立复算

使用 Python 3.10 或更新版本，无第三方程序库。重建 PDF 需要常见 LaTeX 数学宏包和 Latin Modern 字体。

~~~text
python -I -B verify_snapshots.py
pdflatex -interaction=nonstopmode -halt-on-error Finite-Snapshots.tex
pdflatex -interaction=nonstopmode -halt-on-error Finite-Snapshots.tex
~~~

脚本用有理稀疏多项式核对两状态符号、伴随强制项、反向频率不等式，另核验 500 组正则增益、1089 组历史及 3267 组物理归一化因子。三点离散模型的 24 组四步精确递推分别计算前向切向量、反向伴随和含早期电荷的联合变分。最后检查拉普拉斯差在 1 至 24 阶零点的分层机制。程序不能验证无限维紧性、连续方程反向唯一性、粒子前提和奇异极限。
