# Verification record · 核验记录

Lean 4.31.0 · Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` · 2026-12-23

[Commands](../lean/README.md) · [中文复核步骤](../lean/README.zh.md) · [Outputs and hashes](../lean/evidence/README.md) · [Import graph](modules.md)

## The conclusion · 结论

[AllDimensions](../bridge/AllDimensions.lean) proves `Rotating.all_dimensions : Rotating.answer`. The [contract](../lean/Rotating/Contract.lean) has no external family or two-dimensional theorem as a premise. For each fixed integer $n\ge3$, positive $k$ and unit $d$, it produces strictly nested nonempty open obstacles with strictly nested closures. They share one scattered field and one far field. Its Sommerfeld estimate and the $O(1/r)$ bound for the normalized far-field remainder are uniform over all observation directions.

[主证明](../bridge/AllDimensions.lean)直接给出[原始命题](../lean/Rotating/Contract.lean)。先指定维数、正波数和单位方向，再选障碍。两组开集和闭包分别严格嵌套，共用同一散射场和远场。Sommerfeld 条件及归一化远场余项的 $O(1/r)$ 界对全体单位观测方向一致。

| Claim · 要核对的主张 | Source · 源码 | Evidence · 证据 |
| --- | --- | --- |
| Exact original target · 原始类型 | [CheckAnswer](../lean/CheckAnswer.lean) · [CheckCombined](../bridge/CheckCombined.lean) | [Main log](../lean/evidence/AllDimensions.log) · [Fresh replay](../lean/evidence/AllDimensions-fresh.log) |
| Complex physical far field · 物理复远场 | [Neutral](../lean/check/Neutral.lean) · [Match](../lean/check/Match.lean) | [Matching log](../lean/evidence/Match.log) · [Fresh replay](../lean/evidence/Match-fresh.log) |
| Unit incidence and genuine witnesses · 单位入射及非空见证 | [Examples](../tests/Examples.lean) | [Checks](../lean/evidence/Examples-test.log) |
| Transitive axioms · 传递公理 | [CheckPlanar](../bridge/CheckPlanar.lean) · [Review](../lean/check/Review.lean) | [Joint](../lean/evidence/CheckPlanar.log) · [Supplement](../lean/evidence/Review.log) |

The four endpoints `Rotating.all_dimensions`, `Rotating.refute_unique`, `ScatteringTest.matched` and `ScatteringTest.rejected` use only `propext`, `Classical.choice` and `Quot.sound`. The two original tests require the same line.

```lean
example : Rotating.answer := Rotating.all_dimensions
```

四个最终定理均只依赖上述三个标准公理。[联合审计](../bridge/CheckPlanar.lean)检查 472 个模块的声明，其中有 9,323 个定理声明，包含自动生成项。它拒绝项目新增公理、unsafe 声明和超出名单的传递公理。[高维子集审计](../lean/Audit.lean)的 275 个模块、3,789 个定理声明已包含在联合审计内。[补充检查](../lean/check/Review.lean)另检查 FPW 包根、Neutral 和 Match，共 3 个模块、14 个定理声明。

The 472-module audit includes 154 planar modules, 64 modules from the bridge and 254 other modules. It rejects new project axioms, unsafe declarations and transitive axioms outside the allowlist. Its 9,323 theorem declarations include generated ones. The 275-module audit is a subset. The supplementary check covers the FPW package root, Neutral and Match. Review itself is the final import root. The proof project has 481 Lean sources including five standalone tests. The optional [declaration exporter](../tools/DeclIndex.lean) is separate.

## Scope · 范围

The geometry requires a regular real analytic boundary and a homeomorphism of each component with $B^2\times S^{n-2}$. The [stronger statement](../supplement/CommonStatement.lean) and its [proof](../supplement/Labelled.lean) exhibit a common family $P_i$, a strictly enclosed central component and its replacement. A positive count $m$ works for every dimension and illumination. The components themselves may vary with the experiment. The formal claim is topological. Smooth product coordinates are discussed in the paper. The single-component case, the all-ball case and the problem of finding the same pair for multiple illuminations remain outside the conclusion.

形式结论要求每个分量具有正则实解析边界，并与所列乘积空间同胚。[加强定理](../supplement/README.md)逐个标出公共分量，给出严格嵌套的内外中央分量。可在维数和入射波之前选定一个正整数 $m$，两组障碍各有 $m+1$ 个分量。固定的是数量，位置和形状可以随实验变化。书面证明另述光滑乘积坐标。单分量、分量全部同胚于球、同一对障碍适用多组照明等更窄问题仍需另证。

The [paper](paper.en.md) uses an exact outer-circle boundary operator. The [four-region argument](weak-to-physical.md) and the [three-region formal implementation](energy-to-chart.md) are alternative realizations. A kernel check validates the formal statement through the implementation in the source files. It does not certify every auxiliary claim in a different written proof. All reported checks were performed within this project with one toolchain. No external peer review or independent implementation of the kernel is claimed.

[论文](paper.zh.md)采用外圆精确边界算子。另有[四环书面论证](weak-to-physical.md)，[形式实现](energy-to-chart.md)使用三个过渡带。Lean 核验覆盖源码实现的正式结论，其他书面路线的每个辅助命题仍需按其自身推导判断。报告的检查使用同一套 Lean 工具链，属于项目内部复核。没有据此声称通过外部同行评议或第二套内核的独立验证。

[Review](../lean/check/Review.lean) imports both endpoints and the auxiliary modules. Its [fresh replay](../lean/evidence/Review-fresh.log) also completed successfully. 汇总入口包含两种陈述与辅助模块，已通过从空环境重放。

[CheckShared](../supplement/CheckShared.lean) additionally verifies `ScatteringTest.with_shared_components` at its [independent type](../supplement/CommonStatement.lean). The [audit](../lean/evidence/CheckShared.log) covers three more modules containing 27 theorem declarations. Its [fresh replay](../lean/evidence/CheckShared-fresh.log) includes the entire earlier review. The two counts below refer to the original index.

加强审计另查 3 个模块、27 条定理声明，包括 `Rotating.fixed_count` 和 `ScatteringTest.with_shared_components`。它还逐项验收原类型和两份独立表述。最后的空环境重放包含前述全部模块。下文的索引计数仍对应原核验范围。

## Inspect the compiled dependencies · 查看证明项的引用关系

[Search](../catalog/search.html) or use the [machine-readable index](../catalog/declarations.json). It records 11,790 declarations with 84,414 references to local constants. The list includes generated declarations. The 28 stored paths start at the main theorem. For example, the path to the critical estimate runs through `Rotating.Shape.matched` and `Rotating.Shape.matched_in_arena` to `Rotating.Shape.Arena.input_limit`. The comparison with the independent statement follows the original theorem.

[离线检索](../catalog/search.html)和[索引说明](../catalog/README.zh.md)可用来检查编译后声明之间的引用。查找 `input_limit`，可以看到主定理经过两条实际匹配引理到达临界估计。这条引理给出联合解析性和定量误差界，后续主证明只取所需部分。导入图还包括回归检查及替代推导，因此导入某模块不表示主定理直接引用了该模块的每个定理。

## Proof map · 关键依赖

The intermediate results below have local hypotheses. The last rows identify where the construction supplies them. 表内中间定理可带自身所需的前提，最后几行给出这些前提的实际来源。

| File · 文件 | Contribution · 作用 |
| --- | --- |
| [Regression](../lean/Regression.lean) · 回归检查 | Dimension seven, rotation sign, continuity, conditional wall analyticity and first-mode slope continuity and stability passed |
| [Free inverse](../lean/InverseTest.lean) · 自由逆 | All $n\ge2$ at unit wavenumber, compactly supported $C^2$ source. Pointwise Helmholtz equation, outgoing condition and uniform far field |
| [Meridian kernel](../lean/LineProof.lean) · 分离核 | Exact line integral and scalar convergence for the angular integral in every fixed $n\ge3$ |
| [Angular reduction](../lean/MeridianReturn.lean) · 体积积分 | Exact for continuous compactly supported axisymmetric sources at positive transverse radius |
| [Physical field](../lean/AxisField.lean) · 拼接 | Radiation, boundary values and equation from the local meridian problem, with explicit regularity hypotheses |
| [Wave normalization](../lean/ScaleWave.lean) · 波数和方向 | Equivalence of the full statement and the collection of unit axial statements |
| [Planar feedback](../lean/FeedbackArray.lean) · 有限阵列 | Conditional on the array bounds, the normalized field identity, differentiability and the reference derivative |
| [Weak family](../lean/WeakSolve.lean) · 弱解族 | Conditional on fixed-domain and planar hypotheses. The [zero-trace variant](../lean/ZeroCritical.lean) includes the joint endpoint estimate |
| [Shape derivative](../lean/PhysicalLimit.lean) · 形状导数 | Uniform $C^1$ bound in the critical space conditional on analytic input maps and endpoint identification for the physical interpretation |
| [Classical cylinder](../lean/PhysicalWall.lean) · 柱解 | Modal equations and pointwise middle trace. Trial construction requires the actual classical field, trace identities, transversality and geometry |
| [Zero-boundary space](../lean/EnergySpace.lean) · 零边界空间 | Compact embedding on bounded domains, weak derivatives, mass shift and annular restrictions |
| [Energy system](../lean/EnergyCritical.lean) · 能量解族 | Conditional on analytic form, lifting, uniqueness, cancellation and trace inputs. [Annular reduction](../lean/EnergyReturn.lean) requires identification of the source |
| [Full disk](../lean/DiskInverse.lean) · 完整圆盘 | A nonresonant inverse for arbitrarily large radii in scaled coordinates. [Density argument](../lean/DiskObservation.lean) conditional on smooth cutoff identities and weak tests |
| [Deformation](../lean/EnergyIntegral.lean) · 形变 | Almost-everywhere coefficient identities and integral representation on value and gradient bundles. [Incident lifting](../lean/IncidentFamily.lean) realizes the prescribed value and two gradient entries |
| [Joint angles](../lean/TurnEnergy.lean) · 辅助旋转 | Analytic energy family and critical shape derivative estimate with angle, translation, shape and exterior data retained separately. Requires the planar kernel and cancellation conditions |
| [Radial trace](../lean/TraceLow.lean) · 径向迹 | Bounded zero-order endpoint and finite low modes given the two integrable radial derivative inputs |
| [Wall branch](../lean/WallLimit.lean) · 有限半径 | Real flux, persistence of the base slope, local uniqueness, analytic orbit, regular parametrizations and no collisions of distinct phases, conditional on the base problem and rotated columns |
| [Profiles](../lean/DiskProfile.lean) · 平面分量 | Connected exterior for separated ambient disks. Strictly differentiable disk coordinates and regular analytic arcs give analytic defining functions |
| [Physical pair](../lean/PhysicalPair.lean) · 物理障碍 | Conditional unit-axis collision from the planar chart, its linearization, physical collar equations, shifted traces and meridian geometry |
| Kernel · 内核重放 | Ordinary replay of the high-dimensional library and fresh replay through TracePull and RellichCircle passed |
| [Exterior uniqueness](../lean/RellichCircle.lean) · 外圆消失定理 | A classical planar solution in polar coordinates vanishes outside a disk if it satisfies uniform Sommerfeld and has zero total flux on one exterior circle. No far-field expansion is assumed |
| [Trace pullback](../lean/TracePull.lean) · 能量空间的迹 | Bounded pullback under a measure domination bound and bounded radial speed. Field identification uses equality of the weak entries to the classical values and derivatives on the open region |
| [Trace identification](../lean/TraceMatch.lean) · 迹识别 | The translated order-zero traces and local spatial derivatives recover the whole endpoint tower and identify the three critical inputs |
| [Weak uniqueness](../bridge/WeakUnique.lean) · 穿孔域唯一性 | Derived from the weak equation via annular flux, radiation and local mollification |
| [Configured family](../bridge/SolvedFamily.lean) · 解族 | Planar uniqueness and cancellation discharged. The concrete analytic, support and trace inputs are built below |
| [Physical scatter](../lean/PhysicalScatter.lean) · 真实出射场 | Exact ambient volume return and radiation from localized weak data and regularity |
| [Energy to chart](../lean/ChartEnergy.lean) · 物理实现 | The two energy equations, test transport and local meridian hypotheses imply Realizes |
| [Smooth representative](../lean/InteriorSolution.lean) · 内部正则性 | From energy and return equations with compatible coefficients and coordinates, including the change of variables and continuous return data |
| [Boundary condition](../lean/TraceRim.lean) · 声软边界 | Zero endpoint modes and continuous extension imply pointwise cancellation of incident and scattered fields |
| [Collar realization](../lean/ChartCollars.lean) · 柱面覆盖 | The original rim equation follows from the specified collars. Exterior continuity and device geometry remain inputs |
| [Closed rim](../lean/WallExtension.lean) · 边界延拓 | Uniform summable modal decay and a continuous zero extension from the open cylinder |
| [Shape extension](../bridge/ShapeCut.lean) · 闭环带延拓 | A compactly supported continuously differentiable operator field with the exact closed-cylinder values |
| [Joint equations](../bridge/SiteSolve.lean) · 解族 | Analytic solution, both equations and uniqueness for nearby parameters on a configured disk |
| [Covariance](../bridge/SiteCopy.lean) · 坐标协变性 | The same total field works after a change of coordinates with the same physical hole set |
| [Endpoint](../lean/CurveField.lean) · 临界读数 | Exact normalized terminal and low modes assuming compatible collars |
| [Coordinates](../lean/LogCollar.lean) · 领圈 | Angular Haar normalization, logarithmic change of variables and bounded radial speed |
| [Physical geometry](../bridge/WarpRealizes.lean) · 实体几何 | Verified on each finite array given the physical state and the normalized midline values of a chart |
| [Planar limit](../bridge/WarpIdentify.lean) · 平面极限 | The total field agrees with the outgoing planar solution on the entire closed cylinder |
| [Critical coefficient](../bridge/SpectralPotential.lean) · 势系数 | Real analytic inverse-square coefficient at full width |
| [Shape estimate](../bridge/ArenaInputs.lean) · 形状导数 | Uniform $O(R^{-1/2})$ estimate for the value and shape derivative on a fixed ball |
| [Terminal data](../bridge/ArenaTrace.lean) · 末端迹 | Order six from local translations of the same field |
| [Finite radius](../bridge/ArenaPhysical.lean) · 有限半径 | Actual charts and the angular shift identity on each relevant domain |
| [Flat feedback](../bridge/ArenaFlat.lean) · 平面反馈 | Equality on a shape neighborhood with the fixed gain |
| [Same array](../bridge/ArenaMatch.lean) · 同一套装置 | Supplies the matching premise for each dimension |
| [Exact zeros](../lean/WallLimit.lean) · 完整零迹 | Flux, angular orbit, immersion and analytic walls |
| [All dimensions](../bridge/AllDimensions.lean) · 无条件主定理 | Applies the completed construction without extra premises |

## Reproducing the package · 从发布源码复现

[Results](../lean/evidence/reproduction.json) · [Module list](../lean/evidence/replay.log) · [Checksums](../SHA256SUMS)

The standard Lake build and [verification script](../lean/verify.ps1) passed. A second build used [a separate compiler driver](../tools/rebuild.py), recompiled all 476 modules, ran five acceptance scripts and covered all 476 modules in ordinary replay. A further build used exactly the LF bytes of the source distribution. All 485 base input hashes and the four supplementary hashes match. [The extra check](../tools/check_shared.py) used this LF build and completed fresh replay of `CheckShared`. These runs reused the pinned third-party packages and no existing project binaries.

标准 Lake 构建和验收脚本通过。另一条编译流程重编全部 476 个模块，执行 5 份验收脚本，逐模块重放覆盖全部 476 个模块。再从发布版的 LF 源码重编，基础工程 485 项输入与附加证明 4 项输入的哈希全部吻合。加强定理以这次编译的基础模块为输入，汇总入口 `CheckShared` 从空环境重放通过。各次重编都使用已锁定的第三方依赖缓存。工程本身均从空输出目录构建。
