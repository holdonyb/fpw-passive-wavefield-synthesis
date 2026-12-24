# Lean 验证日志

日期：2026-12-25（Asia/Shanghai）

## 工程

- Lean：leanprover/lean4:v4.31.0
- Mathlib：v4.31.0，复用 fpw-two-components/.lake 的固定缓存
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


恢复后再次运行 pwsh -NoProfile -File .\verify.ps1 已成功完成，输出为 PASS: build, direct replay, axiom audit, and source token scan。
