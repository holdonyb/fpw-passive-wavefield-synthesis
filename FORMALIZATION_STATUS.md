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

## 未形式化的外部分析依赖

LocalSynthesis 的存在性本身尚未由 Lean 证明。它依赖研究稿中的 Runge/Herglotz 逼近、Fourier–Bessel 截断、无限维边界积分方程可逆性、全部角模估计、多重散射误差、声软小球容量渐近、球面抽样算子估计、外部 Dirichlet 问题适定性和 Rellich 唯一性。这些内容在当前 Mathlib 依赖中没有现成的 Helmholtz 散射库，因此源码把它们保留为待填充的数学证明目标，未声明任何 axiom 或使用 sorry。

## 验证命令

pwsh -NoProfile -File .\verify.ps1

验证日志见 VERIFICATION_LOG.md。

已有 Lean 工程对应较早的多分量精确非唯一性构造。它们与本稿使用不同的定义、假设和证明接口。
