# 任意有限扩散率比下的二次源项比较和无穷密度入口

Jiangjie Qiu，2026 年 12 月 28 日。工作稿，数学审读待定。OpenAI Codex 协助推导、核算、编程与排版。[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

[阅读 29 页论文](Quadratic-Transport.pdf) · [LaTeX](Quadratic-Transport.tex) · [代数检查](verify_transport.py) · [运行日志](verify_transport.log)

## 四条结论

1. **线性密度的二次源项。** 在四维，对任意给定的可测系数 $1\le\gamma(t,x)\le K<\infty$，记 $\mathcal L u=u_t-\Delta(\gamma u)$。令 $\mathcal L V=0$、$V(0)=1$，$\mathcal L W=V^2$、$W(0)=0$。定理 1 证明 $c_K tV\le W\le C_K tV$ 几乎处处成立。无须先控制 $V$ 的逐点上界。系数导数不进入常数。
2. **给定系数的标量入口唯一性。** 当系数在正时间局部光滑且 $0<\lambda_0\le\lambda\le\lambda_1$，定理 2 给出 $\mathcal L u=-\lambda u^2$ 的唯一无穷密度入口，满足 $u\asymp V/t$。入口只要求存在一列时间趋零时密度在空间局部依测度趋于无穷。正时间带的增长假设见 §1.1。若只知 $\mathcal L u\ge-\lambda_1u^2$，仍有 $u\ge c_K V/(\lambda_1t)$。
3. **四维 A+B 粒子极限的一致下界。** 在慢扩散率及反应系数归一为一的单位下，对每一个候选极限单独固定 $\gamma=(Ka+b)/(a+b)$。由定理 3，任意有限正强度下，几乎必然在所有中心及尺度同时成立

$$
\operatorname{avg}_{[s,2s]\times B(z,\sqrt{s})}\big[s(a+b)\big]^{-p}\le C_{K,p},
\qquad p>0,\qquad (K-1)p<2.
$$

常数与白噪声强度和初始偏置无关。推论 (19) 还控制一直到终端的时间积分热平均。证明只在 §12 使用 [v3](https://doi.org/10.5281/zenodo.25628189) 定理 7 中的正时间紧性、矩界和电荷迹 (40) 来验证入口条件。定理 1 和 2 的证明独立于粒子极限。

4. **另一种齐次估计的精确端点。** 对 $K>1$ 和 $m>0$，存在正一次齐次光滑剖面 $H$，使反应对 $1/H$ 的增长有界且 $H^{-m}$ 的扩散二次型半正定，当且仅当 $m<4\sqrt K/(\sqrt K-1)^2$。§13 在端点也排除了半正定的可能。$m\ge1$ 时 §14 把构造变为定时热界，特别是 $m=1$ 可取 $K<17+12\sqrt2$。$0<m<1$ 时 Jensen 的方向变化，另给依赖模型均值的概率平均界。这个锐端点仅针对 (20) 的方法。

## 核心证明和边界

- §§2–6 先证明 $V$ 的相邻时空盒质量可比，结合点源平方估计推出反 Hölder 不等式。径向的两段显式热超解把正时间空间球质量上界改进至半径的 $2+1/(2K)$ 次幂。利用带 $V$ 权的后向平均不等式，二次源项在趋近终端的一列时间带上可求和。
- §§7–8 重述额外热变量消混合梯度的论证，并以负阶能量唯一性去掉系数光滑假设。§9 先在正时间重启整个线性系统，再用 $L V-\lambda_1 L^2 W$ 作次解。§11 的收缩中只延迟源项，保持原来的 $V$。
- **没有由标量唯一性推出全部 A+B 唯一性。** 两个候选极限产生的 $\gamma$ 可不同，且其 $\lambda=2ab/(a+b)^2$ 可能接近零。本稿只把标量下界用于总密度。配套工作稿将两个候选的唯一性推进到 $1\le K\le11/4$，其证明不依赖本稿。

## 复核

采用 Python 3.12.10 和 SymPy 1.14.0。仅需本文目录的文件。脚本用精确符号代数检查 27 个恒等式，涵盖径向拼接、热变量消项、标量收缩、Hessian 行列式、端点分解及显式剖面曲率。解析估计和极限论证仍须人工数学复审。

~~~sh
python -m pip install sympy==1.14.0
python -B verify_transport.py
pdflatex -interaction=nonstopmode -halt-on-error Quadratic-Transport.tex
pdflatex -interaction=nonstopmode -halt-on-error Quadratic-Transport.tex
~~~
