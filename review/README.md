# 指定半径与有限点插值的复核

固定一束入射平面波，事先给定任意共同半径。对于补集连通的非空紧集，同一个有限声软球阵可以同时逼近邻域中的经典 Helmholtz 目标、精确插值其有限点导数，并达到指定的几何净距及球数下限。[精确命题与构造](../paper/fixedradius.zh.md)说明了维数、波数、观测集和误差的量词。[物理定义](../Passive.lean)沿用外侧连续零迹及一致辐射条件。

此处记录 2026 年 12 月 28 日核对的版本。主证明、六模块补充和两组调用测试分别计数。后两组只检验实际调用的结论。主证明不依赖补充或测试，补充不依赖测试。

| 范围 | 核对的声明数 | 编译入口 | 空环境重验 |
|---|---:|---|---|
| 主证明和原有回归 | 1,996 | [Audit](../Audit.lean) | 通过 |
| 高阶表格补充 | 30 | [TableAudit](../tables/source/TableAudit.lean) | 通过 |
| 主命题调用 | 24 | [AllChecks](main/AllChecks.lean) | 通过 |
| 高阶判据调用 | 4 | [AllChecks](tables/AllChecks.lean) | 通过 |

## 在本地复验

[输入清单](manifest.json)含 176 个主版本输入、7 个补充与审计文件、6 个调用测试文件及 2 个仅含导入的入口。摘要按 LF 换行计算。[逐名公理依赖](axioms.json)列出全部 2,054 个声明。使用 Python 3.9 或更高版本，在仓库根目录运行第一条命令即可离线核对源码和清单。后续命令在 Windows PowerShell 7 中运行，使用 Lean 4.31.0 及 [Lake 锁定的依赖](../lake-manifest.json)。

```powershell
python review/verify.py
pwsh -NoProfile -File ./verify.ps1
$base = "clean-replay-" + [guid]::NewGuid().ToString("N")
pwsh -NoProfile -File ./replay-clean.ps1 -OutputDirectory $base
python review/verify.py --base $base --fresh
```

确认每条命令成功后再运行下一条。常规构建准备本地依赖。冷回放将项目编译到新目录。最后一条命令复查该目录中的主审计日志，在临时目录编译补充和测试，逐名比较公理依赖，再对四个入口分别运行 `leanchecker --fresh`。两个同名入口使用各自独立的对象目录。省略 `--fresh` 可仅作日志核对及额外编译。请使用本次新建的目录，旧对象与当前源码之间的对应关系无法只靠文件名证明。

## 七项原题

| 核查点 | 证明与调用 |
|---|---|
| 每个开方向片内都有可用的单球响应 | [单球外场](../Passive/BallSignal.lean) · [开方向片与厚壳](main/QuantAux.lean) |
| 给定任意正半径下的有限阵列和实际实验 | [补球](../Passive/AddBalls.lean) · [实验](../Passive/Experiments.lean) |
| 一般紧集的固定净空，先选内球再指定新增球半径 | [等价定理](../Passive/CommonAdditions.lean) · [空集与几何检验](main/QuantClearance.lean) |
| 有限维不动点，包括零维 | [不动点](../Passive/BFBrouwer.lean) · [零维检验](main/QuantMain.lean) |
| 满足几何条件的连续实验族 | [连续逼近](../Passive/FamilyRunge.lean) · [移动球阵](../Passive/MovingUnion.lean) |
| 同一实验的统一逼近与有限点精确插值 | [主定理](../Passive/ExactSamples.lean) · [完整物理条件](main/QuantMain.lean) |
| 彼此独立的局部解、任意一阶数据和任意中心厚壳 | [独立取样](../Passive/PointSamples.lean) · [一阶数据](../Passive/FirstSamples.lean) · [厚壳](../Passive/TranslatedShell.lean) · [取样检验](main/QuantSamples.lean) · [线性判据](main/QuantLinear.lean) |

只要求有限点数据时，函数值与全梯度可以自由指定。高阶的完整导数表须在每个点满足重排不变性及所有适用阶次的 Helmholtz 收缩等式。[代数推导](../tables/derivation.zh.md)给出充要条件。[物理充分性](../tables/source/ExactTables.lean)使用主证明中的局部解插值。若同时要求逼近给定目标，精确匹配的是目标自身的导数。

## 证据与限制

主版本从空目录编译了 170 个项目模块。与常规构建共有的 169 个对象中，3,473 个声明出现项的类型和证明值一致。另一次独立编写的检查从空环境按信任级别零重验了 60,817 个可达常量。三个编译器生成的部分定义副本单独隔离，安全证明不依赖它们。四组公理清单均只使用 `Classical.choice`、`Quot.sound`、`propext` 的子集。

有两次检查代码的首版失败。独立检查器遇到语法错误时尚未载入受审对象。修订后先通过对照检查，再通过全量重验。另一处发生在[低阶收缩反例](tables/TableChecks.lean)的辅助测试，Lean 报错后恢复产生的占位项随失败结果一起排除。只改写该测试的证明末尾，保留命题和四项检查，重新编译和内核重验均通过。这里收录通过的版本。

仓库提供受审源码、逐名预期结果和标准内核复验入口。上述独立检查统计来自当次本地复核。独立检查和标准重验共享 Lean 内核，依赖编译好的外部库。结论没有要求球心位于同一球面，没有给出球数统一上界或总面积控制。
