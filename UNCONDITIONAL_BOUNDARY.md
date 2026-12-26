# 无条件版本的边界与可核验替代命题

2026 年 12 月 26 日

## 结论

论文中的定理 1 要求 `K` 的补集连通，目标 `v` 在 `K` 的开邻域内满足同一个 Helmholtz 方程。形式化证明分为两步。

1. [已证明的离散 Runge 定理](paper/runge.zh.md) 以固定入射加同波数有限单位方向波和逼近局部目标，覆盖所有请求的导数。
2. [已证明的被动实现](paper/synthesis.zh.md)用原固定入射和指定正净空，构造有限个被动声软球的真实总场，任意精度逼近该中间场。

[总定理](Passive/Synthesis.lean)在允许的维数下给出了两个原分析输入和局部合成。`Passive.Runge.synthesis_iff_realization` 另证第二步与完整局部合成等价。它表明第二步必须给出独立构造。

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

物理合成的两个条件定理为 `synthesis_from_analytic_interfaces` 和 `runge_and_passive_2d`。现在可用 `Passive.Runge.herglotz` 和 `Passive.Physical.realization` 消去两项输入。形式化的局部合成使用 `Passive.local_synthesis`。上述两个具体 PDE 反例的完整解析过程未纳入 Lean。旧版任意目标接口与可独立赋值的导数表已移除。具体假设见 [形式化状态](FORMALIZATION_STATUS.md)。

给定外域零核性质时，`rellichUnique_of_zero_kernel` 推出同一障碍和入射下的解在外域相等。差场方程、辐射条件与连续零迹已在 Lean 中证明。合成给出了所选球阵的解。任意预先指定阵列的外域存在性和齐次零核性质仍需另证。球内的任意延拓不涉及外域唯一性。
