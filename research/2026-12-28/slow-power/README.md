# 慢相占比、密度阈值与质量集中

[英文研究稿，24 页](Slow-Phase-Exponent.pdf) · [LaTeX 源码](Slow-Phase-Exponent.tex) · [有理数复核](check_slow.py) · [运行记录](check_slow.log)

在平衡连续极限中，把快相的扩散率归一为一，慢相的扩散率记为 $\lambda$。固定正时间并缩放为一。令 $u^\lambda$ 表示带符号密度，$X_\lambda=(u^\lambda)_-$，$q_\lambda=\mathbb P\{u^\lambda>0\}$。以下都是 $\lambda\downarrow0$ 的对数指数，常数因子和精细对数修正尚未确定。

## 一维的三种测量

| 观察量 | 指数 |
| --- | --- |
| 慢相占比及非正占比 | $\mathbb P\{X_\lambda>0\}= \lambda^{1/8+o(1)}$，$1-q_\lambda$ 同阶指数 |
| 固定阈值 | $\mathbb P\{X_\lambda>e^{-1}\}=\lambda^{1/4+o(1)}$ |
| 阈值降为 $\exp(-\lambda^{-\sigma})$，$\sigma\ge0$ | 概率指数为 $\max\{1/8,(1-\sigma)/4\}$。$\sigma>0$ 时 $\mathbb E X_\lambda^{\lambda^\sigma}$ 也有此指数 |

正时间的极限慢相是奇异测度。上述差别表明，在相当多的慢相区域里，密度比固定阈值小得多。用任一固定正数代替 $e^{-1}$ 也有同一指数，证明用第 19 节的质量下界及任意小的正 $\sigma$。

## 三个维度都能证明的部分

- 在 $d=1,2,3$ 和每个固定 $p>0$ 下，$\mathbb E X_\lambda^p=\lambda^{(d/4)(1-p)+o(1)}$。任取固定 $0<\varepsilon<1/2$，极限接触集的 $\lambda^{1/2-\varepsilon}$ 邻域以外，紧集内的慢相质量趋于零。
- 令 $V=U-H$ 表示最优停止值相对立即停止的增益。固定 $s>0$，$\mathbb P\{V(s,0)\le z\}=z^{d/(4-d)+o(1)}$。时间一的极限快相密度 $f$ 满足 $\mathbb P\{f\le e^{-T}\}\le T^{-d/4+o(1)}$，一维指数精确。
- 二、三维有 $c\lambda^{d/4}/\log(e/\lambda)\le1-q_\lambda\le\lambda^{d/8-o(1)}$。目前的反向证明依赖一维路径的分隔，两个维度的精确符号指数仍待解决。

## 证明入口

1. 第 4 至 7 节确定小增益概率。二维和三维在固定中心抬升障碍，一维统计近似单调的布朗路径访问。
2. 第 8 至 14 节在增益的两个水平之间比较慢相热方程。先控制慢相，再利用快慢两相共同的损失测度控制快相存活。慢相越过距离 $R$ 的代价指数为 $R^2/\lambda$，快相在半径 $R$ 内存活的代价指数为 $1/R^2$，忽略对数因素后，两者在 $R=\lambda^{1/4}$ 平衡。
3. 第 15 至 19 节反向利用两条持续为慢相的曲线困住快相。第 20 至 23 节分别处理固定矩、接触集邻域及极限快相小值。

## 复核范围

先取[主稿](../../../source/main.tex)的连续极限，再沿用[零慢速端点稿](../../Slow-Endpoint.tex)的构造与估计。文中的近乎处处收敛沿任意预定序列陈述。粒子数与扩散率同时变化的极限、直接冻结慢粒子的系统均未由这些结论推出。稿件待独立数学审读。

在本目录用 Python 3.10 以上版本运行以下命令，保留断言。脚本只用标准库，检查尺度幂次、水平集误差、端点位置与阈值分段。有限检查不能代替随机分析及偏微分方程证明。

```text
python -I -B check_slow.py
pdflatex -interaction=nonstopmode -halt-on-error Slow-Phase-Exponent.tex
pdflatex -interaction=nonstopmode -halt-on-error Slow-Phase-Exponent.tex
```
