# 二维装置与高维证明的联合核验

[高维库](../lean/README.zh.md) · [核验范围](../docs/verification.md) · [主定理验收](CheckCombined.lean)

[AllDimensions](AllDimensions.lean) 给出无条件主定理及对障碍唯一性的逐参数否定。本目录的 64 个模块在同一个 Lean 环境中使用二维层势、微盘阵列和高维外问题解族。仓库包含全部 154 个所用的二维源文件，见[逐文件校验值](../lean/planar-sources.json)。

## 哪些结论不再需要外加假设

[exists_transverse](PlanarSlope.lean) 给出一个有限装置。它包含固定的幅度参数、盘数、中心采样算子、形状与背景场。选出的形状和背景满足反馈等式与中心投影零点条件。第一角模在中间纬圈的径向斜率实部非零。这个选择发生在量化高维维数与旋转半径之前。

[PlanarArray](PlanarArray.lean) 先用隐函数和固定点选择形状。为了使同一次选择适用于后来识别的场，`germ_select` 在所有符合局部反馈恒等式的可微投影上使用同一个估计。把指标和候选投影配成对子，沿第一坐标拉回原来的极限。算子估计不依赖于候选投影，返回原指标后便得到对所有候选投影的结论。若某个指标没有候选投影，这个全称结论并不提供投影的存在性。

实际阵列的算子界、自由项逼近、归一化和双层势采样来自固定二维版本。`choose_transverse` 把两个邻域同时缩到斜率非零的范围内，又保留原有的场方程。高维主库的 [TraceMatch](../lean/TraceMatch.lean) 单独处理零阶迹和有限模的恢复。

[physical_device](PlanarField.lean) 进一步给出固定非零复常数。对每个邻近形状，反馈方程有唯一解，解在指定开球内。把中心双层势乘以上述常数，再加上阵列的出射场，可以逐点验证主障碍和每个微盘上的零边界值。总场在整个柱面等于归一化柱解乘以该常数。径向坐标为正时，柱面采样点都在全体障碍的闭包之外。证明使用平面同胚盘上的层势公式，不需要假定邻近形状都解析。这里的唯一性指代数反馈方程。固定穿孔域辅助弱方程的齐次唯一性另见 [WeakUnique](WeakUnique.lean)。

## 经典外域唯一性

[PlanarUnique](PlanarUnique.lean) 使用原库的 Helmholtz 和 Sommerfeld 定义。设 D 是包含某圆盘之外全部点的连通开集，场在 D 内具有两阶连续导数。在一个足够大的圆上，若径向导数与场乘以 i 的实内积对角度积分为零，则该场在 D 上恒为零。证明分为三步。

1. `polar` 旋转直角坐标的 Hessian，得到经典极坐标方程和逐方向统一的出射条件。
2. [exterior_zero](../lean/RellichCircle.lean) 在一个圆上用 Parseval 等式，再用[模态通量](../lean/RellichMode.lean)推出外部消失。
3. `continuation` 对每个内部圆盘平移方程。若在圆心附近为零，则任一角模的系数和径向导数在那里都为零。二维库的贝塞尔振幅恒定，故全盘为零。零邻域的集合在 D 中相对开闭，结论传遍 D。

[PlaneTransfer](PlaneTransfer.lean) 和 [OuterZero](OuterZero.lean) 从能量解得到的环带通量推出外圈反馈为零。[WeakContinue](WeakContinue.lean) 使用局部光滑卷积完成弱唯一延拓。[SolvedFamily](SolvedFamily.lean) 给出穿孔域的构造和弱解族，消去了平面唯一性及平面回传两项假设。对于实际装置还需证明场的正则性和换元等条件。见[从能量解到物理场](../docs/energy-to-chart.md)。

[FlatIdentify](FlatIdentify.lean) 在相容领圈、同一障碍及回传间隙上的匹配条件下，证明平面极限等于给定出射场。[SmallDevice](SmallDevice.lean) 允许在任意预先指定的零点邻域选取参考形状。[ShapeCut](ShapeCut.lean) 把整条闭柱的位移算子延拓到平面，同时保留一阶可微性。详见[装置实现](../docs/energy-to-chart.md)。

[SiteSolve](SiteSolve.lean) 为配置完成的装置构造实解析解族，证明平面回传量为零以及附近参数上的唯一性。[SiteFields](SiteFields.lean) 证明同一族的两种物理读数。[SiteCopy](SiteCopy.lean) 证明保持物理孔集和传播参数的重参数化保留同一总场。[WarpInstall](WarpInstall.lean) 完成有限阵列的配置。[WarpTube](WarpTube.lean) 证明每个分量的领圈条件。[WarpIdentify](WarpIdentify.lean) 和 [WarpRealizes](WarpRealizes.lean) 分别完成平面场的识别与有限半径下的几何实现。还需要证明实际柱面系数和末端读数的加权解析性。

## 怎样读最终接口

[PlanarMatch](PlanarMatch.lean) 的 `Device.Matched` 逐维要求以下事实。

1. 给出关于形状、辅助旋转角和环间算子的联合解析输入，其物理参数使用真实降维核。
2. 对中心形状附近的反馈解，零曲率柱面场等于已选二维装置的归一化总场。代码使用整条函数的相等，柱区间外可以选用相同代表。
3. 大半径时实际的经典柱解给出这三项输入，转动坐标后的中间纬圈是原纬圈的角移。
4. [Realizes](../lean/PhysicalPair.lean) 要求实际的局部外问题、环上体势回传、两组子午面障碍与新边界上的场值对应。

`attached_of_match` 用场值相等和内部导数唯一性识别斜率，用加权表示的唯一性识别投影。[PlanarLift](PlanarLift.lean) 继而从可微性和反馈得到实际形状导数同构，再由大半径零壁、物理拼接与缩放得到结论。

## 同一装置如何满足全部前提

[SpectralRead](SpectralRead.lean) 至 [SpectralCut](SpectralCut.lean) 构造闭柱的势系数、切向数据和统一高频截断。[ArenaInputs](ArenaInputs.lean) 给出固定形状球上的值和形状导数收敛。[ArenaLive](ArenaLive.lean) 和 [ArenaTrace](ArenaTrace.lean) 把同一个场的小平移与实际末端导数对应起来。

[ArenaPhysical](ArenaPhysical.lean) 给出有限半径的物理场及其角移等式。[ArenaFlat](ArenaFlat.lean) 在形状邻域内识别极限场。[ArenaMatch](ArenaMatch.lean) 把两者同 [SmallDevice](SmallDevice.lean) 选出的装置及归一化系数放在一起，逐维证明 `Matched`。因此 [AllDimensions](AllDimensions.lean) 可以直接调用 `finish`。[CheckCombined](CheckCombined.lean) 对原始类型进行验收。

## 复核

通常只需按[高维库说明](../lean/README.zh.md)运行独立工程。若另有同版本二维项目并已经编译，可在构建高维库后选做下列交叉比对。从高维项目根目录运行，环境变量指向含有二维 `lean-toolchain` 的目录。

```powershell
./bridge/verify.ps1 -PlanarProject $env:FPW_PLANAR_PROJECT
```

该脚本对照 154 份源码，优先使用指定二维库的已编译模块，在高维工程中重新编译本目录的 64 个模块并执行联合审计、重放和无条件验收。`OrdinaryOnly` 选项可以跳过耗时的全新重放。标准复核与这项选做的比对分开记录。

## English guide

[AllDimensions](AllDimensions.lean) proves `Rotating.answer`. [SmallDevice](SmallDevice.lean) chooses one finite array and normalization. For that same array, [ArenaMatch](ArenaMatch.lean) supplies the matching data at every dimension. [ArenaPhysical](ArenaPhysical.lean) provides the finite-radius solution and angular shift. [ArenaFlat](ArenaFlat.lean) identifies the planar limit throughout a neighborhood. [ArenaInputs](ArenaInputs.lean) gives the uniform bound on the shape derivative.

The [standalone build](../lean/README.md) includes the planar sources. The optional PowerShell command above instead reads a separately compiled planar library after comparing 154 source files. Its output stays within the higher-dimensional project. Use the standalone build to reproduce the release checks.
