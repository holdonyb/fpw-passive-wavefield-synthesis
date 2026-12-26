# 单平面波下被动散射体的局部波场合成

本仓库收录只用一束平面波和有限被动声软散射体进行局部 Helmholtz 波场合成的研究稿。

**2026 年 12 月 26 日更正。** 撤回旧接口足以验证物理解的判断。新版本在外域要求连续零迹，直接从总场求导，并证明非空有限球组的散射场不可能在整个外域恒为零。见[逐项说明和反例回归](FORMALIZATION_STATUS.md)。

**离散 Runge 逼近已在 Lean 中证明。** 对所有维数 $n\ge2$、任意有限阶 $m$ 和补集连通的允许紧集，同一个有限波包可以同时逼近全部指定导数。物理合成还需构造满足指定净空的真实声软球阵列和出射解。

## 文件

- [离散 Runge 证明与 Lean 模块对应](paper/runge.zh.md)
- [中文证明稿](paper/proof.zh.md)
- [HTML 阅读版](paper/proof.zh.html)
- [形式化状态](FORMALIZATION_STATUS.md)
- [无条件边界与反例](UNCONDITIONAL_BOUNDARY.md)

文章研究只使用一束固定平面波和有限个被动声软球时，对任意局部 Helmholtz 解的逼近。内容还包括等半径阵列、有限点相容导数精确插值以及孔洞带来的限制。

## 验证

`Passive.lean` 给出物理问题定义。导入 `Passive.Runge` 后，`Passive.Runge.herglotz` 给出原离散逼近接口的通用实例。`Passive.Runge.synthesis_iff_realization` 证明局部合成与被动实现等价。离散逼近的证明不使用散射结论。

普通 Lake 回放使用 `pwsh -NoProfile -File .\verify.ps1`。需要避开 Lake 高并发调度器时，使用 `pwsh -NoProfile -File .\replay-clean.ps1`。该脚本锁定 Mathlib v4.31.0 的已编译包输出，使用 Lean `-j 1`、全新输出目录、声明审计和源码标记扫描。如果编译包不在 `.lake/packages` 下，传入 `-MathlibCacheRoot <path>`。

物理合成主定理保持条件形式。`UNCONDITIONAL_BOUNDARY.md` 记录了删除目标 Helmholtz 条件、补集连通条件或孔洞限制后的严格反例。Lean 文件同时给出已闭合的 Lipschitz 不变量障碍定理，以及 `{0}` 不能任意逼近 `1` 的具体反例。
