# 三维双粒子湮灭的几何平均归一化与有限对比界

Jiangjie Qiu，2026 年 12 月 28 日。独立工作稿，数学审读待定。OpenAI Codex 协助推导、程序、核算与排版。沿用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

## 新结果

令 $r=(D_A-D_B)/(D_A+D_B)$，$\bar D=(D_A+D_B)/2$，$R=c_3(D_A,D_B)/c_3(\bar D,\bar D)$。沿用原主稿的修正 Lee–Cardy 比值
\[
 R_{\rm LC}(r)=\sqrt{4(2-\sqrt{1+r}-\sqrt{1-r})/r^2}.
\]
在下述已有理论输入成立的条件下，新证明给出
\[
 \boxed{\quad R(r)>R_{\rm LC}(r)+10^{-4}r^2
 \quad (0<|r|\le2/25).\quad}
\]

- 对比半径从上一篇的 $1/25$ 扩至 $2/25=0.08$，对应快慢扩散率之比至多 $27/23$。原来的较小半径有更好的局部余量，可与新结果并用。
- 选择几何平均扩散率作参考、把热势算子平移 $I/2$ 后得到精确变分式。它在常数参考扩散率和常数移项组成的整族中唯一最小化所有可测乘子的最坏单步算子范数。若 $|r|\ge\sqrt8/3$，该族没有任何选择能使这一范数小于 1。这个限制只适用于这类统一压缩估计。
- 新证书独立重算两级正交投影和混合项。无需 v2 附录 C 的旧混合矩形，也无需前两篇工作稿已报的数值。对比度区间由解析小区间与 29 个完整闭区间覆盖。每一段使用固定可测乘子和凹函数端点判据。
- 末段右端的多项式检验值约为 $0.0001211234$。单独撤去标量尾项合并、残余频率分组、四阶均值投影中的任意一项，固定这组阈值与其余界，末端多项式检验均不能通过。详见论文附表与 diagnose.log。这给出不同误差来源对本证书的影响，不构成对实际振幅的反例。

## 假设与边界

模型取三维正方晶格。初始粒子数对跨格点独立同分布，允许同点相关。净电荷期望零、方差严格正。按规则完成初始瞬时抵消后，总粒子数有有限二阶矩。两种粒子以各自正扩散率向每一最近邻跳跃。同点每一异种粒子对以固定正速率或立即湮灭。

工作稿使用 [v2 主稿](https://doi.org/10.5281/zenodo.25314881) 定理 1 的粒子极限、白噪声表示及附录 B 的一维核恒等式，使用 [v3 增补](https://doi.org/10.5281/zenodo.25628189) 第 2–5 节的热势算子范数、仿射范数与可测乘子比较。早前的 Fourier–Hermite 投影方法在本稿重新给出并用于两个分支的全部奇偶阶。本文没有独立证明粒子到连续场的极限，没有解决所有对比度、三维严格凸性、零集问题或四维普遍唯一性。结论是给定理论输入下的计算辅助证明，仍需数学同行独立审阅。

## 文件与复算

- [英文全文 PDF](Geometric-Contrast.pdf) 与 [LaTeX 源码](Geometric-Contrast.tex) 共 16 页，附录包含每段的五个向下舍入系数和所有端点下界。[中文证明导读](Proof.zh-CN.md) 说明关键误差如何闭合。
- [cells.csv](cells.csv) 是完整表。前两列为 $10^5r_\pm$，第三列为 $10^6t$，之后五列是 $10^{12}F_i$，末两列为检验值乘 $10^6$ 后的下取整。表内均为整数。
- [certificate.log](certificate.log) 含小对比区间、29 组端点和最紧单元的各项误差。[rebuild.log](rebuild.log) 记录另一空目录从头构建的结果。[endpoints.log](endpoints.log)、[identities.log](identities.log)、[diagnose.log](diagnose.log) 分别对应独立有理数端点检查、恒等式检查和误差敏感性检查。

只核算已给多项式的端点，用标准库即可。进入本目录后运行

~~~text
python -B check_cells.py
~~~

该命令把系数视为输入。它用有理数、整数平方根及 Machin 公式独立检验 58 个端点。它不检查投影构造及零附近的解析常数。

完整复算在 64 位 Python 3.12.10、NumPy 1.26.4、python-flint 0.9.0 上验证。建议在一份空白副本中运行下列命令。第一行仅用于尚未装好依赖的环境。

~~~text
python -m pip install -r requirements.txt
python -B rebuild.py
python -B audit_identities.py
python -B diagnose.py
~~~

完整构建使用单线程设置和当前目录下的 tmp 缓存。计算不需要联网或其他项目目录。重算表写入 tmp/recomputed.csv，保留原表。不同平台选出的近似因子可能略有差异，所有候选都须通过整数乘积检验。首个投影会保留多个 $2048\times2048$ 高精度矩阵，请预留数 GB 内存。不要使用 Python 的 -O 或 -OO 优化开关。

| 程序 | 作用 |
|---|---|
| [kernel_data.py](kernel_data.py) | 用带解析误差的 Arb 求积、矩递推和容斥构造两级 Gram 矩阵。 |
| [factor_data.py](factor_data.py) | 用精确整数乘法核实短因子，计算遗漏频率上界。 |
| [shift_data.py](shift_data.py) | 从 Hermite 递推和阈值边界式生成符号矩阵，用整数乘法收缩投影。 |
| [verify.py](verify.py) | 检验小对比度解析常数，合并尾项，计算每段下多项式。 |
| [rebuild.py](rebuild.py) | 串行调用完整构建并比较重算表。 |
| [check_cells.py](check_cells.py) | 在系数输入上独立复核凹性符号和端点。 |
| [audit_identities.py](audit_identities.py) | 用高斯单项式积分核对 12000 个符号矩阵元，以热半群二次卷积核对 1152 个混合对角。 |
| [diagnose.py](diagnose.py) | 固定最紧单元，逐项退回较粗估计，检查该多项式何时失去正号。 |

论文使用 pdfLaTeX，编译两遍即可。全文不调用外部图片或图表文件。
