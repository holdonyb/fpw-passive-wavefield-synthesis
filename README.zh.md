# 单平面波下被动散射体的局部波场合成

本仓库收录只用一束平面波和有限被动声软散射体进行局部 Helmholtz 波场合成的研究稿。

**2026 年 12 月 26 日更正。** 撤回旧接口足以验证物理解的判断。新版本在外域要求连续零迹，直接从总场求导，并证明非空有限球组的散射场不可能在整个外域恒为零。总场合成仍依赖离散 Runge 逼近与被动实现，见[逐项说明和反例回归](FORMALIZATION_STATUS.md)。

## 文件

- [中文证明稿](paper/proof.zh.md)
- [HTML 阅读版](paper/proof.zh.html)
- [形式化状态](FORMALIZATION_STATUS.md)
- [无条件边界与反例](UNCONDITIONAL_BOUNDARY.md)

文章研究只使用一束固定平面波和有限个被动声软球时，对任意局部 Helmholtz 解的逼近。内容还包括等半径阵列、有限点相容导数精确插值以及孔洞带来的限制。

## 验证

`Passive.lean` 是已检查的 Lean 4 核心。它形式化了固定入射场、有限声软配置、有限 jet 误差、二维离散 Herglotz 接口、Runge 到有限 jet 的限制，以及被动实现和误差合成的定义与逻辑组合。Helmholtz PDE 密度和实现假设仍作为显式结构字段保留，因为本仓库没有附带 Helmholtz 散射库。

普通 Lake 回放使用 `pwsh -NoProfile -File .\verify.ps1`。需要避开 Lake 高并发调度器时，使用 `pwsh -NoProfile -File .\replay-clean.ps1`。该脚本锁定 Mathlib v4.31.0 的已编译包输出，使用 Lean `-j 1`、全新输出目录、声明审计和源码标记扫描。如果编译包不在 `.lake/packages` 下，传入 `-MathlibCacheRoot <path>`。

物理合成主定理保持条件形式。`UNCONDITIONAL_BOUNDARY.md` 记录了删除目标 Helmholtz 条件、补集连通条件或孔洞限制后的严格反例。Lean 文件同时给出已闭合的 Lipschitz 不变量障碍定理，以及 `{0}` 不能任意逼近 `1` 的具体反例。
