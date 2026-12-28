# Lean 验证日志

## 2026 年 12 月 28 日 · 指定半径及有限点插值

相对 0322c83 增加 38 个 Lean 模块，修改审计入口和单线程回放清单。沿用原有物理定义。主结果见[固定半径及插值](paper/fixedradius.zh.md)、[任意紧集上的新增球判据](Passive/CommonAdditions.lean)与[任意中心的厚球壳](Passive/TranslatedShell.lean)。

主版本在全新输出目录生成 170 个 Lean 对象，1,996 个声明的公理检查与常规构建一致。其中新增 256 项。高阶补充单独核对 30 项，另有 24 条主证明调用和 4 条高阶判据调用。四组分别通过 `leanchecker --fresh`。旧的中断运行和两次检查程序的首版错误均排除在通过记录之外。

[核对范围与复验步骤](review/README.md) · [源码摘要](review/manifest.json) · [逐名公理依赖](review/axioms.json) · [高阶导数表](tables/derivation.zh.md)

## 2026 年 12 月 27 日 · 净空阈值与球壳分离

相对 e975daf 新增 10 个模块，沿用 41cf8ad 的物理问题定义。[证明与量词](paper/sharp.zh.md)分别讨论任意紧集和以原点为中心的厚球壳。

- [SharpThreshold](Passive/SharpThreshold.lean) 给出所有波数下两类闭包相同的充要条件，以及能放内球时的低频一阶分离。[PhysicalGap](Passive/PhysicalGap.lean) 将其用于物理实验。[ExactShell](Passive/ExactShell.lean) 证明非空声软球阵的总场不能在非空外域开集与整空间解相同，并给出包围该阵列的厚球壳上对任意正波数的函数值分离。
- 普通构建完成 2,987 项任务。普通构建与单线程新输出目录重编译分别检查 1,740 个具名声明，增加 127 项，其中 68 项来自新增模块，另 59 项补充旧模块的检查。项目共 132 份 Lean 源码，复用锁定的外部依赖。一次中断的回放未计入结果，已从新目录重新完整运行。
- 独立编译后运行 `leanchecker --fresh -v Audit` 成功。额外遍历的 3,020 个不同项目根中有 2,225 条定理。全部定理和其余安全声明都不依赖基线中由编译器生成的 `factor._unsafe_rec`。对跨模块按需生成的同名等式引理核对了类型与完整证明值。1,740 项声明逐项遍历的公理集合与打印结果一致，仅含 `propext`、`Classical.choice`、`Quot.sound` 的子集。反向检查能拒绝伪造证明并识别隐藏公理。

## 2026 年 12 月 26 日 · 任意给定的正净空

相对 4fb21d5 新增 19 个模块，原始问题定义保持不变。见[完整推导](paper/cavity.zh.md)。

- [FixedDriver](Passive/FixedDriver.lean) 给出固定阵列对任意连续边值的局部有界响应及远区算子范数衰减。[Cavity](Passive/Cavity.lean) 证明实际场、局部经典解与校正波包的闭包等价、内球保留和入射方向无关性。[HoleRadius](Passive/HoleRadius.lean) 证明严格净空下的内球存在判据。
- `verify.ps1` 普通构建完成 2,977 项任务。普通构建和 `replay-clean.ps1` 单线程新目录重编译各通过 1,613 项具名公理检查，新增 171 项。项目有 122 份 Lean 文件。两次均只允许 `propext`、`Classical.choice`、`Quot.sound`，复用锁定的外部依赖缓存。
- 独立运行 `leanchecker --fresh Passive.HoleRadius` 通过，核对全部 121 个库模块。另行遍历安全项目声明的依赖，共 59,963 个不同常量，含 46,110 个证明体与 47 个不透明声明的定义体。基线中一个编译器生成的递归辅助定义不在这些依赖中。把主定理的证明替换为 `True.intro` 时，内核拒绝了它。依赖审查还沿两层证明依赖找出了额外公理。

## 2026 年 12 月 26 日 · 任意指定的有限球阵

相对 ab52af6 新增 13 个模块。沿用 41cf8ad 的 [Passive.lean](Passive.lean)，把原始列表转换为索引族时保持成员条件和整个开外域。见[外域存在性证明](paper/dirichlet.zh.md)。

- [TraceProblem](Passive/TraceProblem.lean) 对每个正频率、每个维数 $n\ge2$ 和每个有限的互不相交闭球族，给出任意连续边值的出射解及开外域唯一性。[Dirichlet](Passive/Dirichlet.lean) 对原始入射问题给出存在性、外域唯一性和光滑性。没有要求试探层势算子本身可逆。
- `verify.ps1` 普通构建完成 2,956 项任务。与 `replay-clean.ps1` 的单线程新目录重编译分别通过同一批 1,442 项具名声明检查，较前版增加 121 项。项目有 103 份 Lean 文件，依赖公理限于 `propext`、`Classical.choice`、`Quot.sound`。新目录重编译复用了所锁定的项目外依赖缓存。
- 独立运行 `leanchecker -v --fresh Passive.Dirichlet` 通过。另行重编译 `TraceProblem`、`Dirichlet` 所得两个对象逐字节一致。对 15 个根声明的依赖遍历涉及 57,458 个不同常量，包含 47 个不透明声明的定义体。没有发现依赖可达的未检查或部分定义。编译器生成的递归辅助常量不在这 15 个根的依赖中。
- 两项反向检查分别验证了内核会拒绝以 `True.intro` 证明 `False`，以及依赖审查会识别隐藏在不透明定义后的额外公理。以上证据依赖本机 Lean 4.31.0，未重新编译 mathlib 全部源码。

## 2026 年 12 月 26 日 · 外域唯一性与孔洞

相对 0829d0c 新增 29 个模块，沿用 41cf8ad 的 [Passive.lean](Passive.lean)。三项结果均要求 $n\ge 2$。详见[外域证明](paper/exterior.zh.md)。

- [Rellich](Passive/Rellich.lean) 证明出射齐次零核、外域唯一性、外域导数一致和合成所选问题的每个解都满足误差要求。没有加入法导数迹假设。
- [Closure](Passive/Closure.lean) 的净空阈值只依赖观测紧集。对任意指定小净空，不能直接套用反向蕴含。[FluxGap](Passive/FluxGap.lean) 则在任何正净空下都有效。固定厚球壳后，同一局部光滑目标和同一正下界排除所有允许的声软场。
- `verify.ps1` 与 `replay-clean.ps1` 均通过。项目共 90 份 Lean 源文件，含 `Passive.lean` 与 `Audit.lean`。新增 279 个具名声明的依赖检查，两次均核验 1,321 项，依赖公理限于 `propext`、`Classical.choice`、`Quot.sound`。新目录回放从项目源码重新编译，复用固定工具链及 8 个依赖包的编译产物。
- 独立复查分别运行 `leanchecker --fresh --verbose Passive.Rellich` 与 `leanchecker --fresh --verbose Passive.FluxGap`。另从空环境、信任等级 0 开始，重验 2,419 个安全项目声明涉及的 59,152 个声明，逐项比较类型、宇宙参数、种类及可用的定义体。正例通过，故意用 `True.intro` 证明 `False` 的反例被内核拒绝。旧的编译器递归辅助声明不在证明依赖中。
- 八项独立复核覆盖声明与量词、边界、依赖来源、内核、模块衔接、反例检验、整体结论和先独立推导再对照。另行编译的例子直接检验阈值等号、空观测集、零阶误差、边界的可达性及同一球壳目标和误差下界。外域存在性对合成所选的问题成立。这个版本尚未证明每个给定球阵存在解。

## 2026 年 12 月 26 日 · 外域场构造与两个分析输入

[总定理](Passive/Synthesis.lean) `Passive.analytic_inputs_and_synthesis` 同时构造离散 Runge 逼近、被动实现和局部合成。对任意自然数 `n m` 仅要求 `2 ≤ n`。原 [Passive.lean](Passive.lean) 与 41cf8ad 的 Git 内容一致，物理界面及其量词未改。补全 46 个分析与合成模块。修正 Lake 清单的本地项目名，Mathlib 仍锁定在 `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`。

- `verify.ps1` 及 `replay-clean.ps1` 均通过。共计 61 份 Lean 源码、1,042 个不同声明，允许依赖限于 `propext`、`Classical.choice`、`Quot.sound`。后者用空的项目输出目录和单线程编译，复用工具链及 8 个依赖的编译目录。
- 独立复核用 Lean 4.31.0 所带的 `leanchecker --fresh -v Passive.Synthesis` 重新检查内核环境。对全部安全项目声明另作从空内核开始的依赖回放，覆盖 57,893 个常量。总定理的依赖闭包有 57,183 个常量，其中 1,398 个属于本项目。编译器生成的递归辅助常量 `Passive.Runge.factor._unsafe_rec` 不在证明依赖中。
- 对三个目标另行展开原始量词，两个方向的等价性均经 Lean 编译。独立数学推导另选正环带作检验。首轮审稿发现局部净空变量重名及[解析说明](paper/synthesis.zh.md)中第二层残差的符号问题。前者改用不同变量名，后者按 `I − T` 更正说明。Lean 证明中的符号正确。上述复核数据均取自修订后的版本。

详见[形式化范围](FORMALIZATION_STATUS.md)及[证明路线](paper/synthesis.zh.md)。常规检查和从空项目目录重放的命令列于[中文说明](README.zh.md)。

## 2026 年 12 月 26 日 · 离散 Runge 定理

`Passive.lean` 与 41cf8ad 的 Git 内容完全一致。新增 13 个分析模块。`verify.ps1` 与 `replay-clean.ps1` 均核对 267 项声明，包含所有 208 项显式命名的 Runge 声明。单线程回放使用独立的项目输出目录，复用已编译的 Mathlib 及依赖。源码标记检查覆盖根目录两个 Lean 文件和 `Passive/` 下的全部 Lean 源码。

独立审查另从空的项目输出目录编译 15 份当时冻结的源码，展开原接口验证任意邻域、紧集、共同误差裕量和同一有限和的所有有序坐标导数，并核对了外域见证的条件式推论。两组独立日志共覆盖 271 个不同声明，依赖并集为 `propext`、`Classical.choice`、`Quot.sound`。复核后把已独立打印的两个结构和三个化简引理也加入常规回放。详见[证明路线](paper/runge.zh.md)。

## 2026 年 12 月 26 日 · 物理接口更正

Lean 4.31.0，Mathlib 锁定修订未变。普通 Lake 构建、直接检查、独立目录单线程编译以及依赖检查均通过。两条脚本各检查 56 项声明，包括定义实例和回归命题。所列依赖均在 propext、Classical.choice、Quot.sound 范围内。两个脚本复用已编译的 Mathlib 依赖。源码扫描范围限本项目两个 Lean 文件。

外域解差的闭合、非空阵列的外域非零散射、零阶与一阶误差约束均已通过内核检查。新旧接口声明不同。以下日志只对应历史源码，原先关于完整物理匹配的判断已撤回，当前范围以 [形式化状态](FORMALIZATION_STATUS.md) 为准。

## 2026 年 12 月 25 日历史记录

## 工程

- Lean：leanprover/lean4:v4.31.0
- Mathlib：v4.31.0，使用 lake-manifest 锁定的 revision `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`
- 目标：Passive

## 已运行命令

    lake --no-ansi --wfail build Passive
    lake env lean -DautoImplicit=false -DwarningAsError=true Passive.lean
    lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
    pwsh -NoProfile -File .\verify.ps1

lake --no-ansi --wfail build Passive 已成功完成。Passive.lean 的直接 Lean 重放和 Audit.lean 的声明依赖打印随后运行，审计包含 `synthesis_from_analytic_interfaces`。verify.ps1 扫描全部 Lean 源码中的 sorry 和 axiom 标记。

独立输出目录重放也已成功完成：

    lake env lean -DautoImplicit=false -DwarningAsError=true Passive.lean -o fresh-build/Passive.olean
    lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean

生成文件为 fresh-build/Passive.olean，大小 542232 字节。

## 验证边界

本次通过证明的是定义层和逻辑组合层。它没有证明 LocalSynthesis 的存在性，因为真实 Helmholtz 分析、边界积分方程和散射唯一性尚未在 Mathlib 中形式化。当前源码没有自定义公理，也没有 sorry。

本轮二维扩展新增并通过源文件重放的声明包括离散 Herglotz 求和、有限 jet 误差限制、二维 Runge 接口、有限 jet 推论和 Runge 加被动实现的合成定理。Audit.lean 已加入这些声明的 print axioms 检查。

本轮主定理量词审计新增了 `LipschitzInvariantObstruction`、
`not_uniformly_approximable_of_lipschitz_invariant` 和
`one_not_uniformly_approximable_by_zero`。它们证明了闭不变量集合不能逼近
不变量非零目标，作为删除物理可达条件后的无条件替代反例。Audit.lean 已加入
这两个反例定理的 `print axioms` 检查。论文中的非零常数和厚球壳出射基本解
反例已写入 `UNCONDITIONAL_BOUNDARY.md`，对应 PDE 通量和延拓步骤仍明确标为
外部分析内容。


恢复后再次运行 pwsh -NoProfile -File .\verify.ps1 已成功完成，输出为 PASS: build, direct replay, axiom audit, and source token scan。

本轮又完成了 HelmholtzTarget2D、HelmholtzRunge2D、PassiveSphereRealizer2D
及其误差合成定理，补充目标场 `ContDiffOn` 平滑性与 jet 导数相容条件，另有
`nonzero_constant_not_helmholtz2D` 反例。Passive.lean 和 Audit.lean 的直接源码
重放已再次通过，审计覆盖这些新增声明。

本轮新增外部 Dirichlet 散射层。`ExternalDirichletProblem`、`ScatteringSolution`、
`ExternalDirichletExistence`、`RellichUnique`、零核证书下的差场唯一性，以及
Runge 加外部被动 realization 的合成均已加入 `Audit.lean`。Lean 只使用这些显式
字段完成逻辑组合，Green 恒等式、Rellich 引理和实际散射存在性仍标为外部分析依赖。

随后补充了泛型 `HelmholtzOperator` 与二维 `HelmholtzEquation2D` 的
`laplacian2D_eq_laplacian`、`helmholtzEquation2D_iff` 桥接，避免二维接口与
外部散射接口使用两套未关联的算子定义。两项桥接也纳入声明审计。

另外证明了固定平面波的 `planeWave_contDiff`，使用 Mathlib 的复指数和实到复
连续线性映射微分定理，未引入任何散射方程公理。

在此基础上又闭合了 `hasFDerivAt_dot`、`hasFDerivAt_planeWave`、两个方向导数、
`laplacian_planeWave` 以及 `helmholtzEquation_planeWave`。后者只需
`dot d d = 1`，即可在 `Set.univ` 上得到固定平面波满足泛型 Helmholtz 方程，
并已纳入声明审计。
同时给出 `helmholtzEquation_planeWave2D`，通过二维算子桥接得到单位方向的
二维特例。

`ExternalDirichletProblem` 现显式要求 `direction_unit`，并由
`externalDirichletProblem_incident_helmholtz` 将全空间平面波方程限制到散射外域。

Rellich 层另加 `RellichDifferenceClosure`，把每一对解的差场 Helmholtz、辐射和
边界输入汇总成 `RellichUnique`，并由 `exists_unique_scattering_solution_of_rellich_certificate`
接入存在唯一性结论。该桥接仍不替代 Green 恒等式与 Rellich 引理本身。

## 低并发 clean replay

命令：

    pwsh -NoProfile -File .\replay-clean.ps1

脚本从 `.lake/packages/*/.lake/build/lib/lean` 收集锁定依赖的编译输出，
在新的 `clean-replay-*` 目录中用 `lean -j 1` 编译 `Passive.lean` 和
`Audit.lean`，随后执行源码标记扫描。该回放不调用 `lake build`，所以不会
在恢复不完整缓存时启动 2052 个并行任务。

实测输出：

    PASS: single-thread clean replay, audit, and source scan; Passive.olean bytes=1169800
    LEAN_PATH roots=8

`Passive.lean`、`Audit.lean` 和源码扫描均以退出码 0 完成。

加入 `planeWave_contDiff` 后再次 clean replay 仍以退出码 0 完成，最新输出为：

    PASS: single-thread clean replay, audit, and source scan; Passive.olean bytes=1185912
    LEAN_PATH roots=8
    output=E:\Work\contexts\fpw-research\fpw-passive-wavefield-synthesis\clean-replay-20261225-184914

加入平面波一阶、二阶导数和 Helmholtz 方程定理后再次 clean replay 仍以退出码 0
完成，最新输出为：

    PASS: single-thread clean replay, audit, and source scan; Passive.olean bytes=1389440
    LEAN_PATH roots=8
    output=E:\Work\contexts\fpw-research\fpw-passive-wavefield-synthesis\clean-replay-20261225-190819

加入 `direction_unit` 与外域入射方程定理后再次 clean replay 仍以退出码 0 完成，
最新输出为：

    PASS: single-thread clean replay, audit, and source scan; Passive.olean bytes=1397648
    LEAN_PATH roots=8
    output=E:\Work\contexts\fpw-research\fpw-passive-wavefield-synthesis\clean-replay-20261225-191329

加入 `RellichDifferenceClosure` 逻辑桥接后再次 clean replay 仍以退出码 0 完成，
最新输出为：

    PASS: single-thread clean replay, audit, and source scan; Passive.olean bytes=1402144
    LEAN_PATH roots=8
    output=E:\Work\contexts\fpw-research\fpw-passive-wavefield-synthesis\clean-replay-20261225-191817
