# 形式化与复核状态

2026 年 12 月 28 日 · Lean 4.31.0 · Mathlib 固定于 lake-manifest.json

## 结论

[Passive.Synthesis](Passive/Synthesis.lean) 已经证明定理 1 的局部逼近结论。对任意自然数 `n m`，只要 `2 ≤ n`，定理 `Passive.analytic_inputs_and_synthesis` 同时给出两个原分析接口的实例和 `LocalSynthesis n m`。问题使用 [Passive.lean](Passive.lean) 中与 41cf8ad 完全相同的定义。[指定球半径的插值](Passive/ExactSamples.lean)使用同一实验逼近紧集上的实际目标，并在给定有限点精确匹配其导数。输入目标只要求在邻域上满足经典方程。其余共球面、总面积限制及第 9.3 节到边界的局部 $H^1$ 迹表述仍属于解析研究稿。

固定半径版本的证据范围见[复核记录](review/README.md)。[正文](paper/fixedradius.zh.md)分别说明了单球响应、误差修复与插值。高阶导数表的显式条件单列在[补充推导](tables/derivation.zh.md)。

撤回对 df3db62 及此前弱接口足以验证物理解的判断。旧条件接口要求对零方向也给出单位方向外部问题。旧局部目标允许独立抄写导数表。旧边界条件还允许在闭障碍上强设零值而在外面保留整束入射波。三种情形均与散射问题不符。此更正没有给出解析稠密性的反例。

## 修订后的定义

- 点使用有限实坐标。球、边界、严格净空和辐射导数均用欧氏长度 sqrt(∑ xᵢ²)。有限维范数等价，连续性及 Fréchet 导数仍可用坐标积空间。
- 局部合成要求维数至少 2、正波数、单位方向、非空紧集及连通补集，目标在开邻域上满足方程并具有二阶与所请求阶数的正则性。
- SynthesisWitness 只通过一个固定入射的 ExternalDirichletProblem 和 ExteriorSynthesisWitness 表达。后者携带实际 ScatteringSolution、严格净空、总场正则性及导数误差。JetField 只有函数值字段。每个导数通过迭代求导计算，空列表代表函数本身。
- 声软条件同时要求边界值为零和从开外域连续到该点。外域 PDE、分解和欧氏 Sommerfeld 条件均为解的必备字段。定义中允许空球组，这只在实际误差已经足够小时提供见证。
- RellichUnique 和零核结论只比较外域上的值。内部延拓没有唯一性要求。代码已证明外域开放、包含足够远的所有点、二阶 Helmholtz 解相减仍满足方程、散射差满足辐射条件。因此从零核到外域唯一性无需额外的差场闭合假设。下文已证明任意给定球阵的零核定理。[存在性证明](Passive/Dirichlet.lean)覆盖全部预先给定的有限不交球阵。

## 离散波逼近

`Passive.Runge.herglotz` 构造了 `HerglotzApproximation n m`。它只需 $2\le n$，对每个 $m$ 都成立。[证明说明](paper/runge.zh.md) 对应 [13 个 Lean 模块](Passive/)。原始问题定义与 41cf8ad 相同。证明直接控制紧集上任意长度不超过 $m$ 的有序坐标导数，用同一批有限实单位方向和复振幅。它没有要求观测集有内点、光滑边界或已给定整个解。

书面稿第 2 节采用另一条路线，使用球面多项式密度。到离散形式时，对所有阶数不超过 m 的导数核同时求积。它们在单位球面乘紧观测集上一致连续，分片直径趋零使有限组误差同时趋零。反向则对每个方向选积分为 1、支撑趋向该点的光滑球冠权重，乘以相应复振幅。由同一一致连续性得到原子和的所有指定导数。再以球面多项式一致逼近这些有限权重，导数核有界，故误差可以任意小。指数符号相反时将方向取负。中间和允许方向抵消，最终物理解的入射始终固定。以上球面求积与密度转换仅属于书面路线。Lean 直接证明离散版本。

`Passive.Runge.synthesis_of_realization` 只需维数条件和 `PassiveRealization`。`Passive.Runge.synthesis_iff_realization` 还形式化了反向推论。固定入射与任意有限单位方向波和本身给出光滑 Helmholtz 目标，把合成应用于它即可得到被动实现。这说明把被动实现保留为假设相当于保留了物理合成的全部难点。该反向推论只用于核对命题强度。

## 被动实现与合成

[被动实现证明](paper/synthesis.zh.md)给出 `Passive.Physical.realization hn m`，构造 `PassiveRealization n m` 的通用实例。起点是各维出射径向解及球面层势的外侧迹公式。选取远处小球的半径与中心使散射主项逼近指定波形，同时控制球面上的自作用和异球作用。在连续边界值空间求不动点，以精确消除迹误差。把有限个弱层逐次放到更远处，控制每次拼合时的反馈和误差。最后在大观测球内从函数值估计得到任意有限阶导数控制。

`Passive.Physical.realize_values` 直接调用上述构造。[Finish](Passive/Finish.lean) 给出实际配置、严格净空、外域解及导数误差。整个被动实现分支未调用局部合成或它的反向等价推论。内部导数估计可以使用先证明的离散 Runge 逼近。将两项输入代入原组合定理即得 `Passive.local_synthesis hn m`。

## 外域解与可达类

[任意球阵的外域解](paper/dirichlet.zh.md)适用于 $n\ge2$、$k>0$。`Passive.Boundary.solve_data` 和 `Passive.Boundary.trace_unique` 对任意有限索引球阵、每球面任意连续复边值给出光滑出射场的存在性及在开外域的唯一性。对组合层势的像只用到它包含在可达迹空间中，另由核逼近和消灭泛函论证得到满射。直接断言该组合层势的密度映射对所有半径都单射会出错，讲义中给出三维反例。

`Passive.exterior_existence` 直接给出原定义的 `ExternalDirichletExistence P`。`Passive.exists_unique_scattering_solution` 比较总场与散射场的外域值。`Passive.exterior_smooth` 将原解定义的外域二阶正则性提升到任意阶。没有假设几何可调整，也没有声称任意光滑障碍的结论已形式化。

[外域证明](paper/exterior.zh.md)给出三个结论，均取 $n\ge 2$。

- [Passive.Conservation.exterior_vanish](Passive/Rellich.lean) 从外侧连续零迹与原辐射条件证明齐次零核，适用于任意有限不交球阵。由此构造 `Passive.rellichCertificate`，得到 `Passive.exterior_unique` 与 `Passive.exterior_jets`。`Passive.synthesis_every_solution` 还给出同一个有解的问题，其每个解的正则性和误差都符合合成要求。
- [Passive.Closure.threshold](Passive/Closure.lean) 在任何紧集上比较可达闭包与自由波包闭包。净空阈值只依赖观测集。`all_clearances_iff` 处理任意正净空。`uniform_gap` 为不在自由波包闭包内的目标给出足够大净空时统一的误差下界。
- [Passive.Conservation.shell_value_gap](Passive/FluxGap.lean) 排除在厚球壳上任意逼近原点出射极点，允许孔内放球，且无需辐射假设。`shell_obstruction_all_clearances` 给出同一正误差对所有正净空、入射方向和有限阶均有效的结论。另一条独立的[球面平均证明](Passive/Shell.lean)直接排除该目标属于自由波包闭包。

## 指定净空下的完整闭包

[固定净空定理](Passive/Cavity.lean)同时刻画原始实际问题、填孔集附近扣去合规内球后的经典解、自由波包加内球出射校正这三类场的可逼近目标。正净空 $b$ 预先给定，目标和阶数不限。内球可以随精度改变。`realize_local` 保留给定局部解的内球，新增球到原点的距离可任意大。`direction_free` 比较不同单位入射方向的闭包。[几何判据](Passive/HoleRadius.lean)判定何时不能放入任何内球，等号也排除内球。

证明包括[任意固定阵列的响应界](Passive/FixedDriver.lean)、[局部解分解](Passive/SplitLocal.lean)和[内外阵列的精确耦合](Passive/Coupled.lean)。仅使用外侧连续零迹，解的内部光滑性由方程推出。没有将极限目标也假定成经典解。[推导及与原研究稿的区别](paper/cavity.zh.md)。

## 净空判据的必要性

- [sharp_threshold、universal_iff、low_frequency_iff](Passive/SharpThreshold.lean) 给出精确量词。在任一固定单位方向和任一固定正阶数下要求所有波数的闭包相同，已足以排除内球。若有空间，任取一颗合规内球，所有充分小的正波数下都有实值驻波见证。固定波数后可共用于所有方向和所有正阶数。
- [physical_gap](Passive/PhysicalGap.lean) 进一步在每个方向上给出一次真实实验和同一正误差，排除全部正阶数下的自由波包极限，包括填孔集邻域上的经典解。
- [no_entire、strict_value_gap、one_ball_shell](Passive/ExactShell.lean) 适用于任意正波数。非空球阵总场在任何非空外域开集内不能等于整空间解。在包围该阵列的以原点为中心的厚球壳上，函数值本身就与自由波包有正距离。该结论不把任意紧集上的一阶判据改成零阶。见[证明](paper/sharp.zh.md)。

## 检验

[Audit.lean](Audit.lean) 中的独立回归包括以下情形。

- 零方向不合法，(1,1) 不在二维欧氏单位闭球。
- 在非空单点集上，任意有限阶、任何正误差及正净空均有入射波自身的精确见证。这只验证一个实例。
- 任意非空观测集上的零目标在误差不超过 1 时需要非零散射。两个反向平面波在原点值相同，但一阶导数表不能互换。
- 任意非空有限球组都有从外部可达的最右端点。若外域散射场恒零，零迹会迫使该点入射波为零，矛盾。这里没有声称单凭这一点已经证明远场唯一性。
- `FullRegression.actual` 从总定理取得原物理字段，包括同一个总场的全部导数及严格共同误差裕量。`FullRegression.quiet` 对任一允许观测集近似零场，容差不超过一时证明所得散射场在外域不恒为零。

两条回放命令都逐项检查声明依赖，拒绝标准三公理以外的依赖。详见 [验证日志](VERIFICATION_LOG.md)。

~~~powershell
pwsh -NoProfile -File ./verify.ps1
pwsh -NoProfile -File ./replay-clean.ps1
~~~
