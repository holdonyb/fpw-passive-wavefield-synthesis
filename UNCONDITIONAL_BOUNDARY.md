# 无条件版本的边界与可核验替代命题

2026 年 12 月 26 日

## 结论

论文中的定理 1 要求 `K` 的补集连通，目标 `v` 在 `K` 的开邻域内满足同一个 Helmholtz 方程。形式化证明分为两步。

1. [已证明的离散 Runge 定理](paper/runge.zh.md) 以固定入射加同波数有限单位方向波和逼近局部目标，覆盖所有请求的导数。
2. [已证明的被动实现](paper/synthesis.zh.md)用原固定入射和指定正净空，构造有限个被动声软球的真实总场，任意精度逼近该中间场。

[总定理](Passive/Synthesis.lean)在允许的维数下给出了两个原分析输入和局部合成。`Passive.Runge.synthesis_iff_realization` 另证第二步与完整局部合成等价。因此，保留第二步作为假设会保留完整的合成难点。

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
`B_r` 内，外部障碍在 `B_r` 外。在半径 `r` 附近取从一递减到零的光滑径向截断。由[截断守恒律 (1)](paper/exterior.zh.md)，截断平方的径向导数与球面通量的乘积积分为零。导数非正且积分为负一，球面通量在该壳中连续。令过渡层厚度趋于零，得任何物理解都满足

\[
\mathcal F_r(U)=\operatorname{Im}\int_{|x|=r}\overline U\,\partial_rU\,dS=0.
\]

壳层含有固定宽度的无障碍邻域，所以 `K` 上的一致逼近通过椭圆内估计给出
`|x|=r` 上的一阶收敛，通量恒等式可传到极限。另一方面，原点出射基本解
`v=G_k(|x|)` 在 `|x|=r` 上的通量等于其非零远场能量，严格为正。故它不能被
任何允许孔内有限声软球的物理解任意逼近。

若禁止孔内放球，障碍更直接。可达极限必须向孔内正则延拓，而出射基本解在
原点有奇性。论文第 9 节还给出了零通量并不足够的径向反例。

## Lean 中的物理障碍与抽象例子

[球壳误差下界](Passive/FluxGap.lean)已经在上述物理定义中证明。对任意 $0<a<b$，只需整个闭球壳处在开外域中，就有一个正的函数值误差下界。Lean 用截断函数测试径向流，由连续零迹直接得到积分守恒，避开边界导数的额外假设。这个证明也适用于孔内有球的配置。见[详细推导](paper/exterior.zh.md)。

`Passive.lean` 现在形式化了一个与上述闭性障碍同型的无条件定理。
`LipschitzInvariantObstruction` 给出一个对 realizable 集合为零、对目标非零、
且对距离 1-Lipschitz 的实值不变量。定理
`not_uniformly_approximable_of_lipschitz_invariant` 证明目标不可能被该集合
任意精度逼近。具体实例
`one_not_uniformly_approximable_by_zero` 证明实数目标 `1` 不能由 realizable
集合 `{0}` 任意精度逼近。该证明完全在 Lean 中闭合，`Audit.lean` 会检查其
声明依赖。

物理合成的两个条件定理为 `synthesis_from_analytic_interfaces` 和 `runge_and_passive_2d`。现在可用 `Passive.Runge.herglotz` 和 `Passive.Physical.realization` 消去两项输入。形式化的局部合成使用 `Passive.local_synthesis`。第一个反例的一般分布论证、第二个反例中零通量并不足够的加强仍属书面论证。旧版任意目标接口与可独立赋值的导数表已移除。具体假设见 [形式化状态](FORMALIZATION_STATUS.md)。

[齐次零核定理](Passive/Rellich.lean)已对任意有限不交球阵给出证明。由此，`rellichUnique_of_zero_kernel` 推出同一障碍和入射下的解在外域相等。差场方程、辐射条件与连续零迹已在 Lean 中证明。[任意给定有限不交球阵的外域存在性](paper/dirichlet.zh.md)也已证明，涵盖所有正波数与允许的维数。球内的任意延拓不涉及外域唯一性。
