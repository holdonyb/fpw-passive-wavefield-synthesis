# 形式化与复核状态

更新日期：2026-12-25（Asia/Shanghai）

- 研究稿：`paper/proof.zh.md`
- HTML 阅读版：`paper/proof.zh.html`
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

## 未形式化的外部分析依赖

二维 RungeApproximation2D 的 approximation 字段仍是外部 PDE 密度结论。当前源码已经证明它如何推出有限 jet 逼近，以及如何和被动实现接口合成 LocalSynthesis。连续 Herglotz 积分、Helmholtz 方程保持性、补集连通下的 Runge 密度、Fourier–Bessel 截断、无限维边界积分方程可逆性、全部角模估计、多重散射误差、声软小球容量渐近、球面抽样算子估计、外部 Dirichlet 问题适定性和 Rellich 唯一性仍未形式化。这些内容在当前 Mathlib 依赖中没有现成的 Helmholtz 散射库，源码未声明任何 axiom 或使用 sorry。

## 验证命令

pwsh -NoProfile -File .\verify.ps1

pwsh -NoProfile -File .\replay-clean.ps1

验证日志见 VERIFICATION_LOG.md。

恢复后已切换到完整的本地 Mathlib 缓存并重新完成工程构建、源码重放、声明审计和
源码标记扫描。`verify.ps1` 会检查每个命令的退出码，避免把依赖失败误报为成功。
`replay-clean.ps1` 将缓存输出显式加入 `LEAN_PATH`，用单线程 Lean 在新目录中
编译 Passive 和 Audit，避免在恢复不完整缓存时误触 Lake 的全量高并发调度。

已有 Lean 工程对应较早的多分量精确非唯一性构造。它们与本稿使用不同的定义、假设和证明接口。
