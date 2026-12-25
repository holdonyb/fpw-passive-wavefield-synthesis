# 无条件版本的边界与可核验替代命题

更新日期：2026-12-25（Asia/Shanghai）

## 结论

论文中的定理 1 是条件定理。它要求 `K` 的补集连通，目标 `v` 在 `K`
的开邻域内满足同一个 Helmholtz 方程，并且还要使用两个分析输入：

1. 补集连通区域上的 Herglotz 密度；
2. Herglotz 产生的局部场可以由有限个被动声软球实现。

这两个输入在 `Passive.lean` 中以 `HerglotzApproximation` 和
`PassiveRealization` 字段表达。源码证明了它们合成 `LocalSynthesis` 的逻辑，
没有把 PDE 结论伪装成 Lean 公理。

把定理 1 改成“任意紧集、任意连续目标、任意孔洞都可逼近”会得到假命题。
下面的两个反例是严格的数学障碍。

## 反例一：目标必须满足 Helmholtz 方程

取 `K` 为含内点的闭球，取非零常数目标 `v=c`。每个允许的物理解在 `K`
邻域中满足

\[
(\Delta+k^2)U=0.
\]

若一列这样的场在 `K` 上一致趋于 `c`，把方程转移到球内的测试函数并取极限，
会得到 `k^2 c=0`。这与 `k>0`、`c\ne0` 矛盾。因此“任意连续目标”的版本
不能成立。这个反例不依赖球阵列的具体构造，正是 PDE 可达类的闭性障碍。

## 反例二：补集连通和孔洞条件不能删除

取厚球壳

\[
K=\{x\in\mathbb R^n:a\le |x|\le b\},\qquad 0<a<b,
\]

并允许障碍放在内孔。选 `a<r<b`。由障碍与 `K` 的正净空，所有内孔障碍都在
`B_r` 内，外部障碍在 `B_r` 外。对 `B_r` 扣除内孔障碍使用 Green 恒等式，
声软边界使每个内边界项为零，于是任何物理解都满足

\[
\mathcal F_r(U)=\operatorname{Im}\int_{|x|=r}\overline U\,\partial_rU\,dS=0.
\]

壳层含有固定宽度的无障碍邻域，所以 `K` 上的一致逼近通过椭圆内估计给出
`|x|=r` 上的一阶收敛，通量恒等式可传到极限。另一方面，原点出射基本解
`v=G_k(|x|)` 在 `|x|=r` 上的通量等于其非零远场能量，严格为正。故它不能被
任何允许孔内有限声软球的物理解任意逼近。

若禁止孔内放球，障碍更直接。可达极限必须向孔内正则延拓，而出射基本解在
原点有奇性。论文第 9 节还给出了零通量并不足够的径向反例。

## Lean 中的无条件替代命题

`Passive.lean` 现在形式化了一个与上述闭性障碍同型的无条件定理。
`LipschitzInvariantObstruction` 给出一个对 realizable 集合为零、对目标非零、
且对距离 1-Lipschitz 的实值不变量。定理
`not_uniformly_approximable_of_lipschitz_invariant` 证明目标不可能被该集合
任意精度逼近。具体实例
`one_not_uniformly_approximable_by_zero` 证明实数目标 `1` 不能由 realizable
集合 `{0}` 任意精度逼近。该证明完全在 Lean 中闭合，`Audit.lean` 会检查其
声明依赖。

对应的无条件逻辑主定理仍是
`synthesis_from_analytic_interfaces`，以及二维的
`runge_and_passive_2d`。它们对显式给出的 Herglotz 密度和被动实现字段无条件
推出 `LocalSynthesis`。真正的 PDE 密度、正容量实现、通量反例和外部 Dirichlet
适定性仍需单独形式化，当前 Mathlib 依赖没有这些散射库。

外部散射层现在使用 `ExternalDirichletProblem` 与 `ScatteringSolution` 显式记录
总场、散射场、Helmholtz 方程、声软边界、Sommerfeld 条件和固定平面波分解。
`RellichUniquenessCondition` 的零核字段足以在 Lean 中证明同一障碍、同一入射的
两个解相等，`exists_unique_scattering_solution_of_wellposed` 则组合存在性与
`RellichUnique`。这里的零核、存在性和 Runge/被动 realization 仍分别对应未形式化
的 Green--Rellich、外部 Dirichlet 和散射密度分析步骤。
