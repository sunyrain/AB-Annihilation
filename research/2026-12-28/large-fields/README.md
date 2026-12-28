# 四维 A+B 湮灭的大场、有限偏移和条件耗竭

Jiangjie Qiu，2026 年 12 月 28 日，独立工作稿，尚待独立数学审读。OpenAI Codex 协助推导、核算、编写代码与排版。论文采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

英文证明见 [Large-Fields.pdf](Large-Fields.pdf)，源文件为 [Large-Fields.tex](Large-Fields.tex)。全文 39 页，PDF 书签直达各节。物理单位的单点常数见首页，归一化与输入见第 1 节。第 38 节列明原预印本与工作稿的版本及引用范围。

## 结果和适用边界

取四维的一个连续极限候选，在物理单位下的扩散率 $D_A,D_B$、反应系数 $k_*$ 和白噪声方差系数 $v$ 均为正，偏置固定。每个结论允许任意固定有限扩散比。以下均以原预印本所列的极限输入为前提。

1. 第 2、10–19 节给出速度 $\lambda^2$ 的联合大偏差原理。观察初始白噪声、两物种密度和正时间反应测度，三者都除以 $\lambda$。有限代价轮廓由初值 $\sqrt v\,h$ 的两相扩散 $u_t=\Delta(D_Au^+-D_Bu^-)$ 给出，代价为 $\|h\|_2^2/2$。密度在正时间紧集上一致收敛，包含零集附近。第 15 节用另一个物种方程分层控制共同反应项。
2. 第 3、5–9、17 节对同一映射的确定性初始偏移建立精确熵恒等式。取 $h\in L^2\cap\dot H^{-1}$，两个物种的加权时空平方变化受初始电荷变化的 $\dot H^{-1}$ 范数平方控制。权重及因子见式 (3)。大偏移极限取到该常数，式 (20) 给出全时空强收敛。每个固定偏移有其满概率集，文中只对预先指定的可数列表取公共版本。
3. 第 4、20–22 节给出单物种在紧集上达到高值及同时维持高值的热核容量公式。单点结论为
   $$-\log\Pr\{Y_i(t,x)\ge\lambda\}\sim 32\pi^2D_i^2t^2\lambda^2/v.$$
   对应控制唯一，条件初始噪声的均值除以 $\lambda$ 后在 $L^2$ 中强收敛。白噪声样本本身不在 $L^2$ 中。
4. 第 23–34 节在上述单点条件下刻画另一个物种的对数尺度。观测点处有
   $$\frac{-\log Y_j(t,x)}{\sqrt\lambda}\longrightarrow 2\sqrt{\pi k_*D_i t/D_j}.$$
   给出了任意正时间紧集上的径向积分轮廓、条件概率收敛和每个固定正阶条件矩的收敛。下界需将布朗路径送至随 $\lambda$ 增长的外部区域，单用紧集上的大偏差轮廓不足以证明。
5. 第 35–37 节另用相对局域化输入。在相同初始噪声上的两个不同候选若有差异，则其逐点均方差之和从 $s$ 到 $T$ 的积分至少以某个正幂 $c s^{-\beta}$ 发散。指数未显式化。这一必要条件仍允许非零差异，**任意强度下的全扩散比唯一性仍待证明**。

粒子极限依赖 [v3](https://doi.org/10.5281/zenodo.25628189) 的电荷迹、正时间矩及有符号高斯导数等输入。第 5 项另依赖 [Sharp Energy](https://github.com/sunyrain/AB-Annihilation/blob/9b73d7ceec7fb5cefac335fc04c43355223bfb0f/research/2026-12-28/sharp-energy/Sharp-Energy.tex) 的相对估计。路径证明使用 [Deep Depletion](https://github.com/sunyrain/AB-Annihilation/blob/9b73d7ceec7fb5cefac335fc04c43355223bfb0f/research/2026-12-28/depletion/Deep-Depletion.tex) 的偏移与变测度思路，未调用其无条件下尾主定理。本文不交换晶格尺度极限和大场极限。

## 独立复核

使用 Python 3.10 或更高版本的标准库。在本目录运行以下命令。

~~~
python -I -B verify_large_fields.py
~~~

输出可与 [verify_large_fields.log](verify_large_fields.log) 逐行对照。[脚本](verify_large_fields.py) 用有理多项式验证混合反应项、对数梯度、熵与电荷抵消、热核尺度、两点最优化、径向速度最小化及几何求和。另有 6912 个有符号差值格点检查和 4 组浮点径向积分校准。后两者是有限算例。程序未验证偏微分方程、概率估计或前置文献。

在含 LaTeX 常用宏包的环境中连续运行两次以下命令即可重新生成带交叉引用的 PDF。

~~~
pdflatex -interaction=nonstopmode -halt-on-error Large-Fields.tex
pdflatex -interaction=nonstopmode -halt-on-error Large-Fields.tex
~~~
