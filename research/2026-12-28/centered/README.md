# 每一步去均值的四维电荷迭代

Jiangjie Qiu，2026 年 12 月 28 日。工作稿，尚待独立数学审读。OpenAI Codex 协助推导、核算、程序和排版。论文采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

[20 页英文稿](Centered-Iteration.pdf) · [LaTeX 源文件](Centered-Iteration.tex) · [有限精确核验](verify_centered.py) · [运行日志](verify_centered.log)

## 结论

固定四维 A+B 湮灭的一个真实候选 $(a,b)$，快慢扩散比 $K>1$，噪声强度固定、有限且为正。记 $n=a+b$，$U_D^n$ 为相应带杀率的热传播。对式 (1) 的正算子

$$
(\mathcal R F)(t)=\int_0^t[U_K^n(t,r)(aF)(r)+U_1^n(t,r)(bF)(r)]\,dr
$$

每步在各时刻减去空间平稳场的期望，得到 $\mathcal C F=\mathcal R F-\mathbb E[\mathcal R F]$。本稿给出一个**固定的局域电荷输入**，在这种每步中心化下仍能排除迭代级数收敛。同期稿 *Localized inputs for the critical charge equation* 处理的中心化仅发生在最终观测。

具体地，在每个二进时间层 $[2^{-j},2^{-j+1}]$ 取 $1/j\le d_j\le1$。有 $0<c_1<C_1$ 和同一个固定输入 $P$，对所有充分大的整数 $N$，
$$
 \left\|\sum_{c_1N\le m\le C_1N}\mathcal C^mP\right\|_{L^2([1/2,1]\times\mathbb P)}
 \ge c\tau\left(\sum_{j=N}^{2N}d_j^2\right)^{1/2}.
$$
范数在同一空间点计算，$\tau$ 可任取于 $(0,1/2]$。

- 取 $d_j=j^{-1/2}$ 时，右端一致为正，级数不满足柯西准则。没有由此断言单个迭代项不趋零。
- 取 $d_j=1/j$ 时，输入的两分量差具有限的时间权重 $t$ 下的平方积分，右端仍为 $N^{-1/2}$ 量级，排除几何衰减。此时级数收敛性仍未确定。
- 取 $d_j=1$ 时，部分和在这些时段的范数至少为 $\sqrt N$ 量级。本文没有证明每步去均值后仍有指数增长。

## 方法和适用范围

第 6–8 节用初始白噪声的局部高频积分构造有界、平滑的平稳场。取复模可保留扩散尺度的相关范围。频率趋于无穷时，该场对于固定的原噪声检验具有独立极限。第 11–13 节在此极限中把中心化迭代与路径刷新计数联系起来。第 14–16 节逐层选择有限频率，确保不同尺度的观测几乎正交。最后得到的输入只用原白噪声。

两组试验场严格为正，共同初迹与电荷微分方程均成立。任意预定有限的谱消失阶和相对局域化均可保留。每组内部使用同一个反应系数，两组间允许系数不同，且每个系数与一的偏差不超过 $\tau d_j$。前两种取法使偏差随时间趋零而一致趋零。**两组场未满足同一单位反应率及其精确高斯导数方程。本稿没有给出非唯一性反例。**

第 4–5、19 节列出前提，包括 [v3](https://doi.org/10.5281/zenodo.25628189) 的粒子极限输入、*Damping across scales at critical annihilation* 的入口及占用估计、*Localized inputs for the critical charge equation* 的截断和路径表示。未调用后两稿的迭代增长主定理。

## 复算

Python 3.10 或更新版本，无需第三方模块。PDF 使用常见 LaTeX 宏包。

~~~
python -I -B verify_centered.py
pdflatex -interaction=nonstopmode -halt-on-error Centered-Iteration.tex
pdflatex -interaction=nonstopmode -halt-on-error Centered-Iteration.tex
~~~

脚本用有理数检查复高斯协方差、尺度幂、16 组求导展开、10 组离散拉普拉斯协方差求和，以及有限 Gram 行和界和 12 步中心化迭代算例。程序无法验证连续概率估计、无限序列选频或前置文献。
