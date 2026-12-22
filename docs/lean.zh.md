# 怎样核对高维 Lean 证明

## 1　先把待证命题单独读一遍

从[独立陈述](../lean/check/Neutral.lean)开始。它只导入 Mathlib。空间是实欧氏空间，方向直接取自单位球面。给定 $`n\ge3`$、$`k>0`$ 和一个单位方向后，才选择两个非空开集。要求 $`D\subsetneq E`$ 和 $`\overline D\subsetneq\overline E`$ 同时成立。这排除了只给边界改名的情形。

读 `obstacle` 时，先看整体，再看分量。整体有紧闭包，外部道路连通。每个边界点附近有实解析定义函数，微分非零，负侧为内部，零集是边界。分量的闭包两两不交，每个分量同胚于 $`B^2\times S^{n-2}`$。三维是实心环面。这里允许有多个分量。

读 `soundSoft` 时，把未知量 $`s`$ 当作散射场，$`u=e^{ikd\cdot x}+s`$ 是总场。方程用 Mathlib 的拉普拉斯算子写在外域。总场在边界为零。辐射条件对整个单位球面一致，径向导数写成 $`Ds(re)[e]`$。远场是球面上的连续复值函数。两个解共用同一对 $`s,F`$。

## 2　原始陈述怎样推出它

[主定理](../bridge/AllDimensions.lean) `Rotating.all_dimensions` 证明了[原始命题](../lean/Rotating/Contract.lean) `answer`。给定任何允许的入射波，都能构造反例。换成第一节的表述需要下面几步。

[Match](../lean/check/Match.lean) 利用有限个闭包分离的分量，把局部定义函数推广到并集的边界。外域是开集，所以可以从连通得到道路连通。它还把坐标二阶导数之和认作拉普拉斯算子，在充分大的球上应用链式法则，并由远场余项的一致 $`C/r`$ 界得到连续函数的一致极限。最后的 `rejected` 对每一组给定参数否定障碍唯一性。

[具体检查](../tests/Examples.lean)取三维、$`k=1`$ 和第一坐标方向。另有检查验证单位振幅、排除空障碍，并证明同一散射场的连续远场唯一。两个障碍能产生同一散射场，这和远场本身的唯一性相容。

## 3　为什么最后几行能固定整套装置

先由 [SpectralCut](../bridge/SpectralCut.lean) 选出统一的高频截断。随后 [SmallDevice](../bridge/SmallDevice.lean) 在足够小的形状邻域内选定有限阵列、最终平面形状和非零归一化常数。这个选择发生在代入空间维数之前。每个维数可以有自己的充分大旋转半径。

[PlanarArray](../bridge/PlanarArray.lean) 和 [PlanarMatch](../bridge/PlanarMatch.lean) 保留微盘阵列对主壁的反馈。求导时必须让阵列给出的有效入射随形状一起改变。最终求逆的是这个完整映射在实际平面零点处的导数。[PlanarSlope](../bridge/PlanarSlope.lean) 给出消除最后一个标量所需的非零斜率。

## 4　从弱解到真实出射场

[能量解说明](energy-to-chart.md)记录实际形式化路线。三个分离区域用于内侧回传、外部体源和辅助圆盘的修正。平面参数处用完整圆盘消去回传。[SiteSolve](../bridge/SiteSolve.lean) 求解固定穿孔圆盘上的方程，得到随形状和外部参数解析变化的弱解。平面唯一性用到了零通量、圆周上的模态衰减与唯一延拓。

弱解只在几乎处处的意义下给出函数。先由内部正则性恢复开集中的经典代表，再由领圈中的模态估计恢复直到壁面的连续性。[RimRealization](../lean/RimRealization.lean) 和 [PhysicalScatter](../lean/PhysicalScatter.lean) 把实际截断源与高维卷积对接。轴邻域和远处都使用高维体势。这一步同时处理轴上正则性和真实出射性。

## 5　临界带宽和形状导数

圆柱长度为 $`2L`$。中间圆上的模态 $`m`$ 需要完整因子 $`e^{L|m|}`$。只得到 $`e^{(L-\epsilon)|m|}`$ 会使高频逆算子失去所需的界。[SpectralHeight](../bridge/SpectralHeight.lean) 分别控制正负模态。[SpectralPotential](../bridge/SpectralPotential.lean) 把 $`(1+y/R)^{-2}`$ 作为乘法算子的两次求逆。势系数用五阶空间，末端读数恢复到六阶。

[CurveSmooth](../lean/CurveSmooth.lean) 与 [ArenaTrace](../bridge/ArenaTrace.lean) 利用小平移恢复实际场的末端导数。[ArenaInputs](../bridge/ArenaInputs.lean) 中的 `input_limit` 在一个固定形状球上给出

```math
\sup_{g\in B(g_*,\delta)}
 \max\{\|F_R(g)-F_\infty(g)\|,\ \|DF_R(g)-DF_\infty(g)\|\}
 \le C R^{-1/2}.
```

这里 `jet` 将值与对形状的 Fréchet 导数配成一对。微盘数和归一化常数都已固定。分离核只用函数值的一致估计，形状导数从固定域上参数的联合解析性取得。

## 6　谁保证两条壁同时为零

[ArenaFlat](../bridge/ArenaFlat.lean) 在形状邻域内识别平面极限。[ArenaPhysical](../bridge/ArenaPhysical.lean) 给出有限半径的相同读数与角移等式。[ArenaMatch](../bridge/ArenaMatch.lean) 由此构造 `Matched` 所需的全部数据。

[WallLimit](../lean/WallLimit.lean) 先求投影方程，再由实势通量和非零斜率推出完整零迹。这时旋转后的候选仍有完整零迹。实际角移等式和解析隐函数的局部唯一性给出内壁的解析轨道。候选形状在求解前只需有限阶控制。最后 [PhysicalPair](../lean/PhysicalPair.lean) 在某个有限半径得到一对实际障碍，[ScaleWave](../lean/ScaleWave.lean) 旋转、缩放到给定参数。

[加强命题](../supplement/CommonStatement.lean)在维数和入射波之前先选 $`m>0`$，用同一个 $`P_i`$ 表示两组里的第 $`i`$ 个被动分量。[Shared](../supplement/Shared.lean)在子午面用一个单独的指标表示中心，保留其余指标，验证闭包分离，并把这份分解带到旋转后的区域。[Labelled](../supplement/Labelled.lean)沿同一条物理解分支得到有限半径的零壁，最后对全部分量作同一个坐标变换。$`m`$ 固定，具体几何位置可以随参数改变。

## 7　复核时要保留哪些区别

[验收文件](../lean/CheckAnswer.lean)直接要求主定理与原命题类型一致。[独立陈述的证明](../lean/check/Match.lean)检查另一种数学表述。[联合审计](../bridge/CheckPlanar.lean)逐个检查所列模块的声明和公理依赖。内核重放重新检查证明项。具体命令及证据见[核验记录](verification.md)。这些步骤使用同一套 Lean 工具链。外部同行复核需另行进行。
