# 单平面波下被动散射体的局部波场合成

**Lean 已证明 $n\ge 2$、任意有限阶的局部合成，包括原来的两个分析输入。** [总定理](Passive/Synthesis.lean)的唯一前提是维数至少为 2。

固定正波数和一束振幅为一、方向给定的平面波。设 $K$ 是补集连通的非空紧集，目标在 $K$ 的某个开邻域内满足同波数的 Helmholtz 方程，并有二阶和所要求阶数的连续导数。任给正容差和正净空，可以找到同一组有限个两两不交的声软闭球，使总场在整个 $K$ 上同时逼近目标及所要求的全部坐标导数。各球面上的**外侧连续零迹严格成立**，散射场满足方向一致的 Sommerfeld 辐射条件。

```lean
import Passive.Synthesis

open Passive

example (n m : ℕ) (hn : 2 ≤ n) :
    Nonempty (HerglotzApproximation n m) ∧
    Nonempty (PassiveRealization n m) ∧ LocalSynthesis n m :=
  analytic_inputs_and_synthesis n m hn
```

- [离散 Runge 逼近](paper/runge.zh.md)给出 `Passive.Runge.herglotz`。同一有限波包同时逼近所有点和指定阶数的导数。
- [被动实现的完整证明](paper/synthesis.zh.md)给出 `Passive.Physical.realization`。先构造远处小球的出射场，再用压缩映射精确解出每组有限球的边界方程。任意给定的有限波包均可实现到指定误差。
- `Passive.local_synthesis` 组合这两步。密度、外域存在性和唯一性都无需作为合成的前提。

## 更正及适用范围

撤回旧版接口足以验证物理解的判断。此次沿用修订版 41cf8ad 的[物理定义](Passive.lean)，要求从外域连续到边界，并直接从总场计算导数。详见[形式化状态与反例回归](FORMALIZATION_STATUS.md)和[不可删除的条件](UNCONDITIONAL_BOUNDARY.md)。

[原研究稿](paper/proof.zh.md)及其 [HTML 阅读版](paper/proof.zh.html)还讨论等半径共球面、面积和间距控制、有限点精确插值及孔洞。上述 Lean 定理只覆盖局部逼近的基本结论。形式化构造允许多层阵列和层间不同半径，没有给出数值算法的复杂度保证，也没有推出任意指定障碍的外域适定性。

## 验证

使用 Lean 4.31.0 和锁定的 Mathlib 依赖，在仓库根目录运行

```powershell
pwsh -NoProfile -File ./verify.ps1
pwsh -NoProfile -File ./replay-clean.ps1
```

第一条命令执行常规 Lake 构建及声明审计。第二条使用全新的项目输出目录和 `lean -j 1` 编译，复用已编译的依赖包。如依赖位于其他目录，可传入 `-MathlibCacheRoot <path>`。两条命令均检查源码标记和公理依赖。详见[验证日志](VERIFICATION_LOG.md)。
