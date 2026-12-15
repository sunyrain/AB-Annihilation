# 异速双组分湮灭的密度与振幅

**Jiangjie Qiu**<br>
清华大学化学工程系 · 2026 年 12 月 15 日 · 尚未经独立同行评议

[英文论文（24 页）](AB-Annihilation.pdf) · [English](README.md) · [论文源码](source/main.tex) · [复现指南](docs/README.md) · [Lean 证明](lean/README.md) · [引用](CITATION.cff) · [中文导读](supplement/AB-Annihilation-Guide-CN.pdf)

**每次湮灭都少了两个粒子。过很长时间后，还能剩下多少？**

一个盒子里有 6 个 A、4 个 B。两对粒子湮灭后，盒子里还有 4 个 A 和 2 个 B。A 仍比 B 多两个。此时只要一个 A 跳出盒子，净数就从 2 变成 1。

![盒内粒子数从 6 个 A 和 4 个 B 变为 4 个 A 和 2 个 B。两次湮灭保持净数为 2，一个 A 离开后净数变为 1。](docs/figures/counts-zh.svg)

图中只记录数量。模型中，粒子在整数格上独立随机游走。A、B 向每个最近邻跳跃的速率分别是 $D_A,D_B>0$。同类粒子可叠放，异类在同一格点相遇时可以立即成对消失，也可以按每对固定速率 $\lambda>0$ 反应。系统没有外源。

## 三维中，为什么时间变为 16 倍，密度趋于原来的八分之一？

到时刻 $t$，粒子扩散的典型距离与 $\sqrt t$ 同阶。在这个尺度上取一个立方盒。各格点的初始净数独立同分布、均值为零，所以盒内初始净数的标准差与格点数的平方根成正比。

| 从 $t$ 到 $16t$ | 三维中的比例 |
| --- | ---: |
| 盒子边长 | $4$ 倍 |
| 格点数 | $64$ 倍 |
| 盒内初始净数的标准差 | $8$ 倍 |
| 初始净数除以格点数后的标准差 | $1/8$ 倍 |

要从这个估算得到长期密度，还要回答两个问题。跨边界的输运会带走多少净数？盒内还会有多少异类粒子共存？[第 2 节](source/main.tex#L96-L221)通过删除一个起点控制输运涨落，再从自由路径的接触时间估计死亡粒子数，避免把同一个粒子反复计入。

[定理 1](source/main.tex#L55-L75)给出了**单个种类的平均密度** $\rho(t)=\mathbb E A_t(0)=\mathbb E B_t(0)$ 的极限。

```math
\lim_{t\to\infty} t^{d/4}\rho(t)=\sqrt v\,c_d(D_A,D_B),\qquad d=1,2,3.
```

因此三维中 $\rho(16t)/\rho(t)\to 1/8$。两种反应规则的首项相同。若看两类之和，密度为 $2\rho(t)$。扩散系数相等时，$c_d(D,D)=(8\pi D)^{-d/4}/\sqrt{2\pi}$。

初始计数对在不同格点独立同分布，同一格点内允许相关。净数 $A_0-B_0$ 的均值为零，方差满足 $0<v<\infty$。有限速率反应还要求 $\mathbb E[(A_0+B_0)^2]<\infty$。立即湮灭时在时刻零先消去所有异类对。

## 两类粒子的扩散系数略有差别时，振幅如何变化？

在三维中固定平均扩散系数 $\bar D=(D_A+D_B)/2$，用 $r=(D_A-D_B)/(D_A+D_B)$ 衡量差异。交换两类粒子不会改变密度。[定理 6](source/main.tex#L473-L511)给出等速附近的二阶展开。

```math
R(r)=\frac{c_3(D_A,D_B)}{c_3(\bar D,\bar D)}
    =1+\kappa r^2+O(|r|^{5/2}).
```

![Lee–Cardy 的二次项系数为 0.15625。区间计算给出 κ 严格大于 0.1595，空心圆表示端点不取。](docs/figures/coefficient-zh.svg)

$0.1595$ 是 $\kappa$ 的严格下界。它比 Lee–Cardy 预测的系数 $5/32$ 高出 $0.00325$。比较两个**振幅**还需控制余项。文中证明了当 $0<|r|\le 10^{-18}$ 时，$R(r)-R_{\mathrm{LC}}(r)>r^2/500$。这个区间是充分条件。任意速差下的符号仍未确定。

## 按问题阅读

| 想核对的结论 | 英文稿位置 | 关键步骤 |
| --- | --- | --- |
| 任意维数的密度衰减阶 | [第 2 节](source/main.tex#L96-L221)，第 2–6 页 | 两侧同阶界 $(1+t)^{-\min(d/4,1)}$ |
| 一至三维的过程极限与密度首项 | [第 3–4 节](source/main.tex#L222-L439)，第 6–12 页 | 空间白噪声出发的两相扩散，振幅见式 (22) |
| 初态略微失衡时少数型的总占据时间 | [第 5 节](source/main.tex#L440-L472)，第 12 页 | 每个格点初始恰有一个粒子，B 的概率比 A 高 $\delta$。三维中 A 的密度对时间的积分渐近于 $K_3\delta^{-1/3}$ |
| 二阶修正的来源 | [第 6–7 节](source/main.tex#L473-L642)，第 12–16 页 | 热方程的一阶响应与绝对值在零点附近的变号贡献 |
| 系数为何严格分离 | [附录 A–C](source/main.tex#L644-L985)，第 17–23 页 | 条件投影、Hermite 展开的尾项和有限求积 |

密度、过程极限和占据时间的证明均不依赖数值计算。区间计算只用于二次项系数的严格比较。[Lean 文件](lean/README.md)检查了部分推导，随机过程极限、偏微分方程比较及程序与公式的对应关系仍需数学复核。[公开文献筛查](calculations/literature/README.md)单独列出检索范围和缺口，不能据此认定首创性。

## 复现计算

在仓库根目录运行，建议使用 Python 3.12，最低版本为 3.10。请保留断言。第一条命令仅需标准库。

```sh
python verify.py
python checks/reproduce.py --archive
python -m pip install -r requirements.txt
python checks/reproduce.py
python verify.py --full
```

| 命令 | 检查内容 |
| --- | --- |
| `python verify.py` | 离线核对 [SHA-256 清单](SHA256SUMS.txt) |
| `python checks/reproduce.py --archive` | 核查文献题名筛查及 RSS 索引 |
| `python checks/reproduce.py` | 使用已保存的矩和求积和，复核终步不等式 |
| `python verify.py --full` | 在临时目录重算附录 A–C 的数值部分，逐项比对 96 行矩数据和求积和，再用新结果核验不等式。[运行记录](checks/verification-python.txt) |
| `bash checks/verify_all.sh` | Linux 下改用原 C++17 与 OpenMP 程序完成求积。[参考记录](checks/verification.txt) |
| `python lean/check.py --fetch` | 使用 Lean 4.22.0 和 Lake 获取 Mathlib 依赖，复核 [8 个文件的 46 个公开定理](lean/checks.txt) |

[复现细节及 PDF 编译](docs/reproduction.md) · [手动运行的 GitHub Actions](.github/workflows/verify.yml) · [插图源码](docs/figures.py) · [中文导读源码](supplement/AB-Annihilation-Guide-CN.tex)

## 大语言模型（LLM）使用说明

OpenAI Codex 协助排版、撰写双语说明、绘图、实现 Python 求积程序、扩充 Lean 公理检查、复算及整理存档元数据。[复现说明](docs/reproduction.md) 列出了检查范围。

## 引用与许可

Jiangjie Qiu. *Density asymptotics for two-species annihilation with unequal diffusivities*. Research manuscript, 15 December 2026. 引用某次计算或形式化证明时，请一并注明提交号。[引用元数据](CITATION.cff)

© 2026 邱江杰。论文及本仓库的原创内容（包括程序、插图和 Lean 证明）采用 [CC BY 4.0 国际许可](https://creativecommons.org/licenses/by/4.0/)。详见[许可全文](LICENSE)。文献元数据、外部依赖等第三方材料保留各自的许可条件。

## 同项目的其他论文

[Forward-Dissipation](https://github.com/sunyrain/Forward-Dissipation) · [Large-Z-Exchange](https://github.com/sunyrain/Large-Z-Exchange) · [Planar-LJ-Crystallization](https://github.com/sunyrain/Planar-LJ-Crystallization)
