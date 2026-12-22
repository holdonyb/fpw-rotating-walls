# Lean 核验

[English](README.md) · [阅读导引](../docs/lean.zh.md) · [核验记录](../docs/verification.md) · [模块索引](../docs/modules.md)

[原始命题](Rotating/Contract.lean)与[无条件主定理](../bridge/AllDimensions.lean)相符。[验收文件](CheckAnswer.lean)保留了原来的这一行。

```lean
example : Rotating.answer := Rotating.all_dimensions
```

主定理没有把外问题解族、可逆导数或联合匹配当作附加假设。先给定维数、正波数及单位方向，再选出两组不同的障碍。较小开集及其闭包分别严格包含在较大开集及其闭包中。允许多个分量。两组障碍共用一个满足 Sommerfeld 条件和一致远场展开的散射场。

## 不看构造，先核对命题

1. [Neutral](check/Neutral.lean) 只导入 Mathlib。先读 `obstacle`、`soundSoft`、`uniqueness` 和 `counterexamples`。方程用 Mathlib 的拉普拉斯算子，辐射和远场条件均为单位球面上的一致收敛。
2. [Match](check/Match.lean) 从原定理推出这份陈述。`ScatteringTest.rejected` 对每一束给定的波否定障碍唯一性。比较的对象是闭包，因此不能靠改变边界归属得到反例。
3. [Examples](../tests/Examples.lean) 代入三维、第一坐标方向和单位波数，检验振幅与两种退化情形，并证明同一散射场的远场唯一。
4. [Review](check/Review.lean) 同时导入两种表述及辅助分支，供从空环境重放。

## 用 Lake 编译

使用[锁定的 Lean 版本](lean-toolchain)和[依赖清单](lake-manifest.json)。仓库包含所需的全部二维源文件。[来源清单](planar-sources.json)列出 154 份源码的上游提交和 SHA-256。请保留 LF 换行符。以下命令在本目录运行，保留相邻的 `bridge` 和 `tests` 目录。

```sh
lake exe cache get
lake --no-cache --no-ansi --wfail build FPW Rotating Exterior Checked Joint Independent
lake env lean -DautoImplicit=false -DwarningAsError=true CheckAnswer.lean
lake env lean --root=../bridge -DautoImplicit=false -DwarningAsError=true ../bridge/CheckPlanar.lean
lake env lean --root=check -DautoImplicit=false -DwarningAsError=true check/Match.lean
lake env leanchecker --fresh -v AllDimensions
lake env leanchecker --fresh -v Review
```

第一条命令取得锁定的第三方依赖及编译缓存，已有依赖时可以省略。复核期间避免执行 `lake update`。内存有限时可设置 `LEAN_NUM_THREADS=2`。全新重放连同导入的声明一起检查，耗时通常高于增量编译。

准备好依赖后，PowerShell 可直接运行完整脚本。

```powershell
./verify.ps1
```

脚本比对二维源码清单，严格编译全部目标，用 `--no-build` 检查构建记录，执行两份审计、回归检查、两份原始类型验收、独立表述的匹配证明、具体算例和内核重放。每次结果写入 `record/` 下的新目录。指定 `-NoBuild` 仍需通过构建记录检查。成功完成时最后显示 `ROTATING_VERIFICATION_PASS`。

## 从空目录重编全部项目源码

另一种方法使用 Python 3.11 或更高版本、Git、Lean 及第三方编译依赖。从本目录执行下列命令。

```sh
python ../tools/rebuild.py -j 2 --threads 2 --replay all
```

脚本检查依赖提交，按导入顺序重编工程，再执行审计。Lean 搜索路径只含新输出目录和第三方依赖的编译目录。脚本比对联合审计的模块名单与源文件，检查独立陈述没有导入工程模块，并核对常规重放对全部模块的覆盖。最后从空环境分别重放 `AllDimensions` 和 `Review`。成功后，源码哈希、版本及审计计数写入 `result.json`。

已有整套第三方依赖时可用 `--packages PATH` 指向九个锁定仓库所在的目录。`--out PATH` 可以指定尚未创建的输出目录。默认 `fresh` 执行全新重放，`--replay all` 额外逐模块重放，`none` 仅供编译排查。

## 如何理解结果

主定理、逐参数的唯一性否定和独立表述的两个最终定理，公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。审计中的定理计数包括自动生成的声明。独立陈述的检查和两种编译方式共用 Lean 内核，均属于项目内部复核。详细范围见[核验记录](../docs/verification.md)。

## 核对公共分量

[加强结论](../supplement/README.md)另有独立命题和审计。用 Lake 重编后，在本目录执行下列命令。

```sh
python ../tools/check_shared.py
```

若基础模块由 `rebuild.py` 生成，另加 `--compiled PATH` 指定其输出目录。第三方依赖放在其他位置时可再加 `--packages PATH`。脚本在新目录编译 4 份附加源码，检查额外 3 个模块和 27 条定理声明，逐个重放 4 个模块，再从空环境重放 `CheckShared`。这个入口包含 `Review`。通过后显示 `SHARED_VERIFICATION_PASS`。
