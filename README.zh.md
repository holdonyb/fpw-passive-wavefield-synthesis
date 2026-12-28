# 单平面波下被动散射体的局部波场合成

**Lean 已证明 $n\ge 2$、任意有限阶的局部合成，包括原来的两个分析输入。** [总定理](Passive/Synthesis.lean)的唯一前提是维数至少为 2。

固定正波数和一束振幅为一、方向给定的平面波。设 $K$ 是补集连通的非空紧集，目标在 $K$ 的某个开邻域内满足同波数的 Helmholtz 方程，并有二阶和所要求阶数的连续导数。任给正容差和正净空，可以找到同一组有限个两两不交的声软闭球，使总场在整个 $K$ 上同时逼近目标及所要求的全部坐标导数。各球面上的**外侧连续零迹严格成立**，散射场满足方向一致的 Sommerfeld 辐射条件。

## 预先指定半径，同时精确插值

给定非空紧集 $K$，其补集连通。目标只需在 $K$ 的邻域上是经典 $C^2$ 解。固定同一束入射波和任意半径 $a>0$，把每个球的半径都指定成 $a$。对有限集 $S\subseteq K$，可以用同一组球同时做到以下三件事。

- 在 $K$ 上把函数值及至 $m$ 阶的全部坐标导数误差压到指定容差以下。
- 在 $S$ 上精确匹配目标的函数值和至 $j$ 阶的所有导数，允许 $m<j$ 和 $S=\varnothing$。
- 让每个球到 $K$ 的净距和任意两球的表面间距超过各自指定的界，球数至少达到给定下限。

[主定理](Passive/ExactSamples.lean)要求同一实验有解且**每个解**均达标。[推导](paper/fixedradius.zh.md)解释了单球可能遇到的零响应方向，以及如何用连续实验族得到精确等式。只规定有限点数据时，各点可独立指定[函数值和全梯度](Passive/FirstSamples.lean)。[高阶导数表的代数条件](tables/derivation.zh.md)单独核验。

[复核记录](review/README.md)列出七项原题和复验命令。主版本的 1,996 条声明、补充的 30 条声明与 28 项调用测试均已通过，见[逐名公理依赖](review/axioms.json)。

## 两个基础分析输入

```lean
import Passive.Synthesis

open Passive

example (n m : ℕ) (hn : 2 ≤ n) :
    Nonempty (HerglotzApproximation n m) ∧
    Nonempty (PassiveRealization n m) ∧ LocalSynthesis n m :=
  analytic_inputs_and_synthesis n m hn
```

- [离散 Runge 逼近](paper/runge.zh.md)给出 `Passive.Runge.herglotz`。同一有限波包同时逼近所有点和指定阶数的导数。
- [被动实现的完整证明](paper/synthesis.zh.md)给出 `Passive.Physical.realization`。先构造远处小球的出射场，再用压缩映射精确解出所构造球阵的边界方程。任意给定的有限波包均可实现到指定误差。
- `Passive.local_synthesis` 组合这两步。密度、外域存在性和唯一性都无需作为合成的前提。

## 外域解的存在性、唯一性与孔洞

[任意给定有限球阵的存在性](Passive/Dirichlet.lean)对所有 $n\ge2$、$k>0$ 成立，包括空阵。`Passive.exterior_existence`、`Passive.exists_unique_scattering_solution` 及 `Passive.exterior_smooth` 分别给出存在性、外域唯一解和外域光滑性。索引形式下，[任意连续复边值](Passive/TraceProblem.lean)也有出射解。无需小半径、非共振条件或边界法导数迹，详见[完整证明](paper/dirichlet.zh.md)。

[外域唯一性](Passive/Rellich.lean)适用于 $n\ge 2$ 下任意给定的有限不交球阵。满足外侧连续零迹的出射齐次解必为零，无需另设边界导数迹或远场展开。对合成选出的阵列，`Passive.synthesis_every_solution` 同时保证存在解和**每个解**都达到同样的导数误差要求。

对任意紧集 $K$，包括空集，[存在只依赖于 $K$ 的正净空阈值](Passive/Closure.lean)。规定的净空达到或超过它时，可达闭包恰等于有限同频自由波包的闭包。要求所有正净空都能逼近时也有同样的刻画。在任意厚球壳 $0<a\le |x|\le b$、$a<b$ 上，[存在一个光滑局部目标](Passive/FluxGap.lean)，即使允许孔内放球，它与所有允许声软场之间仍有统一的正函数值误差下界。见[三项结论的证明](paper/exterior.zh.md)。

对**任意指定的正净空**，[Passive.Cavity.fixed_clearance](Passive/Cavity.lean) 给出了任意紧集和有限阶下的完整闭包刻画。在填孔集中保留满足净空的内球。从填孔集的开邻域扣去内球后，可用满足外侧连续零迹的经典 Helmholtz 解，也可用有限波包加内球的唯一出射校正。内球允许随精度改变。给定一个这样的场，可以保留它的内球，把其他球全部放到任意远处，使实际总场以任意精度逼近它。可达闭包与单位入射方向无关。[证明](paper/cavity.zh.md)还给出了任一固定阵列对连续边值的出射响应在无穷远处按 $|x|^{-(n-1)/2}$ 衰减的算子范数估计。

## 净空阈值与厚球壳

[锐阈值定理](Passive/SharpThreshold.lean)给出物理闭包与自由波包闭包对**所有波数、方向及阶数**相等的充要条件。填孔集中每一点到 $K$ 的距离都要小于或等于 $b$，等号也会排除内球。若有放球余地，则对所有充分小的正波数、所有方向和所有 $m\ge1$，物理闭包严格较大。可选[一次实际实验](Passive/PhysicalGap.lean)，它对每个正阶数都与自由波包闭包有同一正误差下界。

对**任一正波数**还有单独的[球壳函数值结论](Passive/ExactShell.lean)。只要非空球阵包含在 $|x|\le t$ 内，它的总场就无法在原点为球心的厚壳 $t\le |x|\le r$、$0<t<r$ 上被自由波包一致逼近。例如净空为 $b$ 时，可取原点单位球及内外半径为 $b+2,b+3$ 的球壳。见[两类分离定理的证明](paper/sharp.zh.md)。

## 更正及适用范围

撤回旧版接口足以验证物理解的判断。此次沿用修订版 41cf8ad 的[物理定义](Passive.lean)，要求从外域连续到边界，并直接从总场计算导数。详见[形式化状态与反例回归](FORMALIZATION_STATUS.md)和[不可删除的条件](UNCONDITIONAL_BOUNDARY.md)。

[原研究稿](paper/proof.zh.md)及其 [HTML 阅读版](paper/proof.zh.html)还讨论共球面、总面积和第 9.3 节到边界的局部 $H^1$ 迹表述。本次指定半径的构造允许多层，各层的球心无须共球面。这些额外限制与数值复杂度保证都在本次 Lean 结论之外。

## 验证

使用 Lean 4.31.0 和锁定的 Mathlib 依赖，在仓库根目录运行

```powershell
pwsh -NoProfile -File ./verify.ps1
pwsh -NoProfile -File ./replay-clean.ps1
```

第一条命令执行常规 Lake 构建及声明审计。第二条使用全新的项目输出目录和 `lean -j 1` 编译，复用已编译的依赖包。如依赖位于其他目录，可传入 `-MathlibCacheRoot <path>`。两条命令均检查源码标记和公理依赖。详见[验证日志](VERIFICATION_LOG.md)。

使用上面冷回放输出的目录，按[四组复验步骤](review/README.md)编译高阶补充和两组测试，并运行 Lean 空环境内核检查。
