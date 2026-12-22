# Check outputs · 验收输出

The logs below are UTF-8 transcripts of local Lean runs. Line endings are normalized to LF. [Source hashes](source-sha256.json) cover 481 Lean files and the four toolchain, build and provenance files. The inventory counts verification scripts too. Hashes use the LF bytes stored by Git. It can be compared with a checkout independently of the compiler.

以下日志保留本地 Lean 输出，统一为 UTF-8、LF 换行。[源码校验值](source-sha256.json)覆盖 481 份 Lean 文件以及 4 份工具链、构建和来源文件。这里计入了验收脚本，和导入图的节点数口径不同。哈希按 Git 保存的 LF 版本计算。

| Output · 输出 | What to inspect · 核对内容 |
| --- | --- |
| [Main theorem](AllDimensions.log) | `Rotating.all_dimensions` and `Rotating.refute_unique` · 无条件主定理与逐参数否定 |
| [Original test](CheckAnswer.log) · [Joint test](CheckCombined.log) | Exact type in both tests · 两处均直接使用原始类型 |
| [Mathlib statement](Match.log) · [Concrete checks](Examples-test.log) | Matching and degeneracy checks · 独立陈述及具体算例 |
| [Joint audit](CheckPlanar.log) | 472 names and 9,323 theorem declarations · 完整的构造依赖 |
| [Subset audit](Audit.log) | 275 of those modules and 3,789 theorem declarations · 已包含在上一行 |
| [Supplement](Review.log) | FPW root, Neutral, Match · 3 个模块、14 个定理声明 |
| [Regression](Regression.log) | Signs, dimensional descent and stability of the slope · 回归检查 |
| [Main replay](AllDimensions-kernel.log) · [Fresh](AllDimensions-fresh.log) | Ordinary and empty-environment replay of the main result · 主定理两种重放 |
| [Independent formulation](Match-kernel.log) · [Fresh](Match-fresh.log) | The same two checks for the matching proof · 另一表述的两种重放 |
| [Complete root](Review-kernel.log) · [Fresh](Review-fresh.log) | Main proof, independent problem and auxiliary branches · 汇总入口的两种重放 |

`leanchecker -v` prints the module name before completing its work. The replay runs linked above exited with code zero. A printed module name alone cannot establish success. To verify these outputs, run the [build and replay commands](../README.md) on the sources.

`leanchecker -v` 会先打印模块名。这里所列重放进程均以状态码 0 退出。只看到模块名不足以判定成功。请用[复核命令](../README.zh.md)在相同源码上复现。

## Common components · 公共分量

[Four additional hashes](shared-sha256.json) cover the [strengthening](../../supplement/README.md). [CheckShared](CheckShared.log) records a separate audit of three modules and 27 theorem declarations. The fourth file is the audit and combined entry point.

[加强定理的哈希](shared-sha256.json)覆盖 4 份附加源码。[联合输出](CheckShared.log)单列 3 个模块和 27 条定理声明。第 4 份文件是汇总与审计入口。

[CommonStatement](CommonStatement-kernel.log) · [Shared](Shared-kernel.log) · [Labelled](Labelled-kernel.log) · [CheckShared](CheckShared-kernel.log) · [Fresh CheckShared](CheckShared-fresh.log)

All four ordinary replays and the fresh replay of the combined root exited successfully. The final root imports `Review` and `Labelled`.

四次常规重放和最后的空环境重放均以退出码 0 结束。汇总入口同时导入 `Review` 与 `Labelled`。

## Recompilation · 重编记录

The [results](reproduction.json) list the locked dependencies, the two inventories and the checks performed. The [ordinary replay list](replay.log) is sorted by module from the successful full run. It covers 476 distinct base modules. The optional declaration exporter is outside the proof. The checks reused compiled third-party dependencies and started with empty project output directories.

[结果汇总](reproduction.json)列出依赖提交、两份源码清单及各项核验结果。[常规重放清单](replay.log)从成功运行的日志按模块名排序，覆盖 476 个不同的基础模块。导出检索索引的程序不参与证明。重编使用锁定的第三方依赖缓存，工程自身的输出目录从空目录开始。
