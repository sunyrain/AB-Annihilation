# 四维 A+B 临界入口唯一性推进到扩散率比 25/8

Jiangjie Qiu · 2026 年 12 月 29 日 · 英文研究工作稿，数学证明尚待独立审读。OpenAI Codex 协助推导、复核、程序和排版。采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

[英文论文 PDF](Backward-Heat.pdf) · [LaTeX 源文件](Backward-Heat.tex) · [独立复核脚本](verify_backward.py) · [运行日志](verify_backward.log)

## 结论与研究价值

把快、慢扩散率记作 $d_f\ge d_s>0$，有效反应系数记作 $k_*$，初始电荷方差为 $v>0$。在 [v3 主稿](https://doi.org/10.5281/zenodo.25628189) 定理 7 的四维粒子模型及下述极限前提下，本稿给出的比较范围为

$$
1\le K=d_f/d_s\le25/8,\qquad 0<\sigma=k_*\sqrt v/d_s<\infty .
$$

同一初始白噪声上的两个候选极限，只要参数和极限偏置相同，就在所有正时间几乎必然相同。包含平衡情形和主稿的临界符号偏置，也允许比较同电荷方差的不同平衡初始律。由此得到相应的路径和重标均值收敛。平衡时任一物种的平均密度满足 $t\rho(t)\to c_4>1/k_*$。

前一份 [Heat-Flux 工作稿](https://github.com/sunyrain/AB-Annihilation/blob/babb73c3d07852a374ddb3b061ae729f563dc1b1/research/2026-12-28/heat/Heat-Flux.tex) 得到 $11/4$。本次把相对对比度 $(K-1)/(K+1)$ 从 $7/15$ 推至 $17/33$，跨过 $1/2$。新论证直接比较两个候选，未要求每个候选分别自相似，也未假设不同初始化之间存在连续变形。

## 新方法

1. **交叉反应项的精确支撑，§§4–5。** 令 $c_i=t a_i,\ e_i=t b_i,\ c=(c_1+c_2)/2,\ M=(c_1e_2+c_2e_1)/2$。取 $H_i$ 为 $c_i,e_i$ 的两倍对数平均。对于 $0<\tau\le4$，
   $$
   \tau c+\frac{M}{c}\ \ge\
   \min_{z>0}\frac{(\tau+z)\log z}{2(z-1)}\,
        \frac{2}{H_1^{-1}+H_2^{-1}} .
   $$
   在两对相同且比例最优时取等。证明只需一元最小化和双曲函数不等式。
2. **逆三次矩和反向热权，§§6–10。** 逆均值的扩散估计把参考热速取为平均扩散率的 $2/5$，保留通量中来自单位阵的项。对 $A=a_1-a_2$ 直接用 $F=A^2/\bar a$，其中 $\bar a=(a_1+a_2)/2$。在积分时让权函数解向过去传播的有源热方程。交叉支撑控制权函数，避免移动分母产生的新二次项。
3. **高强度的例外集，§§10–10.1、13–19。** 剩余误差由小密度事件的热平均的平方控制。沿初始高斯方向积分给出小电荷时空体积的 $9/19$ 次幂界。再用重采样和相互独立的噪声块，把局部六阶概率矩转成与差值本身成比例的界。
4. **倾斜传播与低频，§§11、16–25。** 先对正向切换密度做指数加权，再由对偶控制伴随的零阶项，最后估计状态差与拉普拉斯。中等强度时在前后两段路径上使用同一指数权，每个观测时刻单独投影到噪声球。低频代价只在快种差值上承担主要系数。时间比较保留电荷与快种差值乘积的符号。

## 数值核验

下表的分界点是两套估计的交接位置。$\log$ 为自然对数，$P=A-(b_1-b_2)$。最后两列是第 25 节最终不等式的严格正余量下界。二者同时为正，才可推出 $A=P=0$。

| 强度 | 投影半径 | 时间拼接余量下界 | 频谱代价上界 | $A$ 系数下界 | $P$ 系数下界 |
|---|---:|---:|---:|---:|---:|
| $\log\sigma\le360$ | 77 | 0.011 | 0.058144 | 0.00626 | 0.000297 |
| $\log\sigma\ge360$ | 440 | 0.046 | 0.039346 | 0.02025 | 0.000997 |

程序在有理多项式环中核对 10 个恒等式，用 160 位 Arb 实球核对其余标量不等式。两种热权分别使用 161 条仿射上界与 8192 个时间小区间的上和，所得上界约为 $0.09843807$ 和 $0.15846872$。高强度例外集的相对代价小于 $3.36\times10^{-7}$。所有严格判断使用区间端点。

## 依赖和边界

- 沿用 [v3](https://doi.org/10.5281/zenodo.25628189) 定理 7、9、(40)、(U2)–(U5) 的紧性、共同噪声可测性、均方电荷迹、高斯弱导数和正时间带矩界。主稿的强度归一化为 $2\sigma/(K+1)$。
- 原定理 10 的证明开头写有 $|r|\le1/2$。本稿 §§1–2 与 [Critical-Bands 第一页](https://github.com/sunyrain/AB-Annihilation/blob/babb73c3d07852a374ddb3b061ae729f563dc1b1/research/Critical-Bands.tex) 说明所用前置步骤对每个固定有限扩散比成立。一般比值的载流子极限见主稿 [influence](https://github.com/sunyrain/AB-Annihilation/blob/babb73c3d07852a374ddb3b061ae729f563dc1b1/source/influence.tex)。本稿另行推导所需的带权核及重采样估计。前稿的唯一性结论没有参与证明。
- 标量程序无法验证初始奇点、随机场极限、弱导数、空间谱分解等解析步骤。工作稿与其依赖都需要独立数学审阅。
- **尚未解决全部扩散比下的唯一性。** $K>25/8$ 时仍有中间强度范围待处理。也没有断言任意只具有分布初迹的连续方程解唯一。

## 独立复算

核验只需本目录内的脚本。测试使用 Python 3.12.10 和 python-flint 0.9.0，须保持断言开启。重建 PDF 需要常用 LaTeX 宏包与 Latin Modern 字体。

~~~sh
python -m pip install python-flint==0.9.0
python -B verify_backward.py
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Backward-Heat.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Backward-Heat.tex
~~~

将输出与 [verify_backward.log](verify_backward.log) 对照。计算不需要外部输入、粒子模拟或论文 PDF。
