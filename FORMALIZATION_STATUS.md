# 形式化与复核状态

更新日期：2026-12-25（Asia/Shanghai）

- 研究稿：`paper/proof.zh.md`
- HTML 阅读版：`paper/proof.zh.html`
- 无条件边界与反例：`UNCONDITIONAL_BOUNDARY.md`
- Lean 4：Passive.lean 核心模块已建立并通过构建
- 外部同行评审：尚无
- 当前范围：任意固定维数的局部逼近、等半径阵列、有限点相容导数插值和孔洞限制，均以研究稿中的假设为准

## 已形式化

- Point n、固定平面波 planeWave、有限声软球 Ball 和有限配置 Configuration
- 球间互斥、正净空、声软边界和 Sommerfeld 辐射条件的定义
- 物理总场的固定入射分解 total = planeWave + scattered
- 以有限坐标 jet 为接口的 CmError、物理见证 SynthesisWitness 和局部逼近逻辑骨架
- 误差三角不等式、总场分解和声软边界取值定理
- 二维离散 Herglotz 波的有限求和定义及同方向振幅叠加定理
- 任意有限点和有限 jet 采样集的误差限制定理
- 带明确目标解谓词的二维 Runge 逼近接口
- Runge 逼近误差与被动实现误差的二维合成定理
- 二维目标的显式 Helmholtz 方程、开邻域、补集连通和 jet 函数值相容条件
- 二维目标场的 `ContDiffOn` 平滑性和 jet 与迭代方向导数相容条件
- 泛型 `HelmholtzOperator` 与二维 Laplacian 方程之间的可验证等价桥接
- 固定平面波在任意有限维点空间上的 `ContDiff ℝ 2` 正则性
- 固定平面波的一阶、二阶方向导数与 Laplacian 计算，以及单位方向下在全空间
  满足 Helmholtz 方程的定理
- 二维单位方向的固定平面波 Helmholtz 方程特例
- 外部 Dirichlet 问题的单位入射方向字段，以及入射平面波在散射外域上的
  Helmholtz 方程定理
- 带这些条件的二维 Runge 逼近结构和声软球阵列实现结构
- Helmholtz Runge 逼近到有限 jet 的推论，以及与被动球阵列的完整误差合成
- 正波数下非零常数不能满足二维 Helmholtz 方程的形式化反例
- `ExternalDirichletProblem`、`ScatteringSolution` 和外部 Dirichlet 散射场的
  Helmholtz、`ContDiffOn`、声软边界、Sommerfeld 与入射分解字段
- `RellichUniquenessCondition` 零核证书下的差场唯一性引理，以及存在性加
  `RellichUnique` 得到的唯一散射解组合定理
- `RellichDifferenceClosure` 将逐对差场分析输入汇总为 `RellichUnique`，再接入
  外部 Dirichlet 的存在唯一性结论
- 带外部散射解的 Runge 到被动实现合成和到原 `SynthesisWitness` 的投影
- Lipschitz 不变量造成的闭性障碍定理，以及 `{0}` 不能任意逼近 `1` 的具体反例

## 主定理的量词审计

论文定理 1 不是无条件定理。`K` 的补集连通和目标在 `K` 邻域内满足
Helmholtz 方程是必要的量词条件。论文第 8 节的非零常数反例否定了任意连续
目标版本，第 9.2 节的厚球壳与出射基本解反例否定了删除补集连通和孔洞约束
的版本。上述物理反例的 PDE、Green 恒等式和通量估计尚未在 Mathlib 中形式化。
当前可无条件闭合的替代主张是 `synthesis_from_analytic_interfaces`，它从
显式 `HerglotzApproximation` 与 `PassiveRealization` 字段推出 `LocalSynthesis`。

外部散射层把存在性写成 `ExternalDirichletExistence`，把 Rellich 唯一性写成
`RellichUnique` 或带零核字段的 `RellichUniquenessCondition`。Lean 已证明在这些
字段给定时两个同一入射、同一障碍的解相等，并把解接入 Runge 与被动球阵列合成。
Green 恒等式、Rellich 引理和外部 Dirichlet 适定性本身仍未在当前 Mathlib 依赖中
证明，因此这些字段是明确的外部分析输入，不是源码中的隐藏公理。

## 未形式化的外部分析依赖

二维 RungeApproximation2D 的 approximation 字段仍是外部 PDE 密度结论。当前源码已经证明它如何推出有限 jet 逼近，以及如何和被动实现接口合成 LocalSynthesis。连续 Herglotz 积分、Helmholtz 方程保持性、补集连通下的 Runge 密度、Fourier–Bessel 截断、无限维边界积分方程可逆性、全部角模估计、多重散射误差、声软小球容量渐近、球面抽样算子估计、外部 Dirichlet 问题适定性、Rellich 唯一性和厚球壳通量反例仍未形式化。这些内容在当前 Mathlib 依赖中没有现成的 Helmholtz 散射库，源码未声明任何 axiom 或使用 sorry。

## 验证命令

pwsh -NoProfile -File .\verify.ps1

pwsh -NoProfile -File .\replay-clean.ps1

验证日志见 VERIFICATION_LOG.md。

恢复后已切换到完整的本地 Mathlib 缓存并重新完成工程构建、源码重放、声明审计和
源码标记扫描。`verify.ps1` 会检查每个命令的退出码，避免把依赖失败误报为成功。
`replay-clean.ps1` 将缓存输出显式加入 `LEAN_PATH`，用单线程 Lean 在新目录中
编译 Passive 和 Audit，避免在恢复不完整缓存时误触 Lake 的全量高并发调度。

已有 Lean 工程对应较早的多分量精确非唯一性构造。它们与本稿使用不同的定义、假设和证明接口。
