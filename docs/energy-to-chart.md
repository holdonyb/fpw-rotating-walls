# 从穿孔域能量解到物理散射场

2026-12-23 · Lean 核验说明

[原始陈述](../lean/Rotating/Contract.lean)要求任意固定维数、波数和方向下的一对障碍。本文按[主定理](../bridge/AllDimensions.lean)实际使用的路线，说明在同一套有限装置上如何从弱方程得到有连续边界值的实际物理场，如何读出柱面数据并控制形状导数，以及怎样在有限半径消掉全部边界迹。

## 1. 圆盘与三个过渡环

设障碍闭包包含在半径 $A>0$ 的闭圆盘内。选取完整辅助圆盘半径 $B>A+6$，使频率 1 时的实 Hilbert 空间弱算子可逆。[physical_disk](../lean/DiskScale.lean)把单位盘谱的选择移回物理坐标。[install](../bridge/SolvedFamily.lean)在有限个闭包分离、可由全平面同胚表示的盘上逐个挖孔，证明剩余开域连通。这里的 $B$ 与高维旋转半径 $R$ 分别选择。

与[四环书面推导](weak-to-physical.md)有两处差别。

* 代码把第一环的连续回传函数记录在整个 $I=\overline{B_{A+2}}$ 上。取第一截断 $c$ 在内侧为一，在 $I$ 的内部降至零，只有一个较窄的过渡环贡献交换子。坐标变形可以落在 $I$ 内。测试函数在这个过渡环上需与原函数相同。
* 第二、第三环使用同一个上升截断 $m$，过渡带 $S$ 为半径 $A+3$ 到 $A+4$。外圈下降截断 $p$ 在 $O$ 内变化，半径为 $A+5$ 到 $A+6$。因此 $I,S,O$ 两两正距。见 [RingLayout](../lean/RingLayout.lean)。

合并环只需要在平面参数 $t=0$ 使用完整盘消去，此时势恒为零。有限半径时保留可能非零的外圈修正。测试函数支撑避开外圈，物理拼接在 $S$ 外侧仅用真体势。[transport](../lean/TestTransport.lean)显式要求测试函数在外圈消失。有限半径上没有使用四环推导中须在两个不同环上分别取一、零的势截断条件。实际形变在物理子域中的势项由[坐标系数](../bridge/ShapeCoeff.lean)与[柱上系数](../bridge/SpectralPotential.lean)分别识别。

## 2. 平面弱解的两件事

记 $P=-\Delta-1$，$B_m=[P,m]$。局部源在弱意义下由值和两条一阶弱导数给出。[weak_product](../lean/EnergyMask.lean)与[adjoint_load](../lean/MaskMeasure.lean)处理两个不同能量空间间的乘积、对偶和符号。

对任意满足内侧支撑条件的变形及提升，平面参数下的完整盘解与 $m u$ 相同。先对光滑逼近元构造 $p(G_2*B_m u)$，再用有界逆及分离区域上的连续积分算子取极限。内盘上 $m=0$、$p=1$，按面积几乎处处成立的零值由连续性提升到每个观测点。[planar](../lean/PlanarReturn.lean)覆盖任意连续内源和两种提升情形。此处的平面消去没有预设弱解到边界光滑。

对齐次方程，[exterior_match](../lean/RingField.lean)把中间开环上的能量解与一个真实平面出射场对应。[weak_flux](../lean/RingFlux.lean)用乘以虚数单位及径向截断的测试函数，得到加权通量的面积积分为零。[CircleBalance](../lean/CircleBalance.lean)使用极坐标、Parseval 和模态通量守恒，利用径向截断导数的积分为 $-1$ 推出圆周通量为零。[from_flux](../bridge/PlaneTransfer.lean)推出源环外侧场恒零，故外圈反馈也为零。[shell_zero](../bridge/OuterZero.lean)同时得到整个穿孔域中的齐次弱方程以及中间环带几乎处处为零。

[WeakRegular](../lean/WeakRegular.lean)由实弱方程及乘以虚数单位的方程恢复复测试恒等式。在支撑不碰壁的球内，用光滑卷积得到经典 Helmholtz 解。[Mollify](../lean/Mollify.lean)采用内外半径比固定为 $1:2$ 的逼近恒等族。[weak_continue](../bridge/WeakContinue.lean)在每个较小球上对所有充分小的卷积半径使用经典延拓，再取几乎处处极限。没有先假设弱解是经典解。由值映射的单射性，能量解本身为零。见 [unique](../bridge/WeakUnique.lean)。

## 3. 有限半径与真实出射场

[solved_family](../bridge/SolvedFamily.lean)给出联合解析弱解族、平面消去、有限半径的两条方程，以及临界范数中观测值和形状导数的同球 $O(R^{-1/2})$ 估计。解析系数、支撑、端点读取和柱方程数据仍作为输入。该估计用于真实反馈前必须核对读取映射。

设实际维数为 $N=n+2$，$\rho=R+y$。写 $w$ 为变换后的散射场。取
$$
 U(x,\rho)=(R/\rho)^{n/2}w(x,\rho-R).
$$
[UndoWeight](../lean/UndoWeight.lean)验证此式恢复入射相位为 $e^{ix}$ 的原始总场。[lifted_comm](../lean/AxisSlice.lean)与[local_source](../lean/ShellSource.lean)把母线上的弱交换子变成真实高维体源。物理截断为 $1-m$，其负交换子给出 $B_m$ 的正号。[exact_return](../lean/PhysicalSource.lean)从源环邻域的值对应推出体势在 $I$ 上的精确回传等式。[core_copy](../lean/ReturnCopy.lean)从体势在分离区域的光滑性得到测试所需的光滑延拓。

[local_equation](../lean/WeakLocal.lean)在已知局部光滑代表时将弱等式提升为逐点等式。[local_problem](../lean/MeridianProblem.lean)验证升维轴、支撑、截断和两项交换子。[physical_scatter](../lean/PhysicalScatter.lean)推出原始的 `solves`，包括真实出射性和全方向复远场余项估计。它以局部弱等式、区域内光滑代表及边界数据为条件。

[chart_of_energy](../lean/ChartEnergy.lean)直接接收解族输出中的两条方程，并推出 [Realizes](../lean/PhysicalPair.lean)。它在同一组子午面输入上消去外圈测试、识别内源，检查原障碍边界及新增边界。结论仍有下节所列前提。

## 4. 从能量解恢复开集内的场

以下是三环实现中已经单独编译核验的推导。固定有界开集 $V$，其闭包满足 $R+y>0$。设参考坐标到物理子午面的映射 $F$ 是全平面 $C^1$ 微分同胚，$F^{-1}(V)\subset\Omega$，导数和势系数满足 [InteriorSolution](../lean/InteriorSolution.lean) 中的逐项对应。这里需要 $F$ 和逆映射均为 $C^1$。仅给出双 Lipschitz 延拓不能应用这个版本。

1. [CompactGraph](../lean/CompactGraph.lean) 用紧支撑磨光逼近证明 $C^1_c(\Omega)$ 属于零延拓的能量空间。[PullAxes](../lean/PullAxes.lean) 以此构造每个 $\varphi\circ F$。先在光滑场上做分部积分和换元，再利用图范数下的稠密性得到 [physical_energy](../lean/PullClosure.lean)。[physical_mass](../lean/PullMass.lean) 核对带行列式的势项。[test_transport](../lean/PullTransport.lean) 合并两式，证明原来的测试换元条件。
2. 设 $\delta$ 是带符号的光滑紧支撑截断。由 [lift_graph](../lean/LiftGraph.lean)，解族给出的提升 $l$ 是 $\delta(x) I(Fx)$ 的值及一阶导数组成的能量元，其中 $I$ 是变换后的入射场。[local_squares](../lean/PullSquare.lean) 只用可测性和换元，构造 $(u+l)_0\circ F^{-1}$ 与其势项的局部平方可积代表。下标 $0$ 表示值分量。
3. [transport_continuous](../lean/InteriorReturn.lean) 对任意连续回传数据成立。先作 Tietze 延拓，再用光滑逼近及截断，由弱源泛函的连续性取极限。这避免了在证明源环正则性之前假定回传已光滑。
4. [weak_complex](../lean/InteriorWeak.lean) 对 $\varphi$ 与 $i\varphi$ 使用实弱方程，得到共轭场的复分布恒等式。对任意支撑在开集内的光滑截断 $a$，[localize_lap](../lean/InteriorCut.lean) 证明
$$
\Delta(au)=a\Delta u-(\Delta a)u+2\sum_j\partial_j((\partial_j a)u).
$$
若所有这样的局部乘积都在 $H^s$，则右侧在 $H^{s-1}$。利用二阶 Bessel 算子 $1-(2\pi)^{-2}\Delta$，[gain](../lean/InteriorGain.lean) 给出 $au\in H^{s+1}$。[all_orders](../lean/InteriorOrder.lean) 从 $s=0$ 起迭代。[moments](../lean/InteriorMoments.lean) 证明各阶频率矩可积，逆变换给出光滑代表。开集上用可数子覆盖拼接，见 [representative](../lean/InteriorPatch.lean)。[meridian_regular](../lean/InteriorEquation.lean) 将其用于实际的逆平方势。
5. [smooth_from_return](../lean/InteriorPhysical.lean) 先在内圈以外取齐次弱方程。外源环与内圈有严格间隙，因此能在外源环的开邻域取得光滑代表。再由真实体势得到内圈回传的光滑延拓，处理整个 $V$ 上的非齐次弱方程。[interior_from_energy](../lean/InteriorSolution.lean) 从两条能量方程及坐标条件直接输出这个光滑代表及几乎处处对应。

## 5. 角模态与原障碍边界

[gradient_on](../lean/TraceGradient.lean) 由开集上场值与一个 $C^1$ 函数几乎处处相等，推出两条弱导数和经典导数几乎处处相等。[physical_total](../lean/TraceSolution.lean) 据此把截断为 $-1$ 的柱面区域中的能量解识别为变换后的总场，得到角模态读数。

设柱坐标映射在闭柱上连续，在开柱上有连续的径向速度，具有所需的面积控制，且初始圆周落在 $\Omega$ 外。对每个紧支撑逼近元，初始圆周上的函数值为零。由端点读取算子连续，[initial_zero](../lean/TraceZero.lean) 将所有初始模态为零传给任意能量解。若存在连续到该端的代表，则傅里叶重构给出逐点零值。[sound_soft](../lean/TraceRim.lean) 恢复入射项的符号。[chart_of_collars](../lean/ChartCollars.lean) 在原障碍的每个边界点使用这样的坐标，推出物理实现。该定理需要外侧连续性，已经不需要另给原障碍上的零值。

### 从能量迹到外侧连续性

[OpenTrace](../lean/OpenTrace.lean) 在开柱上用光滑紧支撑逼近和子列收敛取得每个角模态，初始端的读数为零。此时尚未给总场指定连续的边值。设 $u_j$ 是场的第 $j$ 个模态，$V$ 是拉回后的实系数。在开柱内，
$$
u_j''=j^2u_j-(Vu)_j.
$$
[TraceMultiplier](../lean/TraceMultiplier.lean) 用连续的能量迹路径及乘法估计一致控制右端的 $(Vu)_j$。在 $|u_j|$ 的正内部最大点，沿该点的复相位投影为实标量，二阶导数非正，所以 $j^2|u_j|\le |(Vu)_j|$，见 [ode_maximum](../lean/ModeMaximum.lean)。另一端取在外部开集内，角向二阶导数给同阶控制。零模态单独由连续性控制。

由 [decay](../lean/OpenCylinder.lean) 得到闭柱上一致的 $|u_j|\le C/(1+j^2)$。[extension](../lean/WallExtension.lean) 用一致绝对收敛恢复连续代表，初始端逐点为零。[RimDescent](../lean/RimDescent.lean) 再把紧矩形上的连续性传回物理边界。所需几何条件列在 [Tube](../lean/RimState.lean) 中，包含领圈覆盖、面积控制、共形导数和支撑条件。

[state_from_energy](../lean/RimEnergy.lean) 从能量方程构造内部总场。[realizes_of_state](../lean/RimRealization.lean) 对具备上述领圈及相容几何的图给出物理实现。平面极限用 [flat_from_energy](../lean/FlatState.lean)，再由 [identify](../bridge/FlatIdentify.lean) 在回传环间匹配、边界覆盖和几何相容条件下识别成给定的平面出射场。第 7 至 11 节把这些前提同时代入同一阵列。

## 6. 对照实际装置时的坐标接缝

[四环推导](weak-to-physical.md) 在参考端圈外把位移沿法线常值延拓，外侧法向导数为零，内侧未必为零。为应用 [test_transport](../lean/PullTransport.lean)，先在未变形的同心圆环上处理接缝。

记 $Q(z)$ 为将形状参数送到柱上相对位移的实线性算子。由 [ShapeJet](../bridge/ShapeJet.lean) 和 [ShapeLog](../bridge/ShapeLog.lean)，它在闭环带上具有算子范数意义的连续一阶导数。局部对数的选择由周期性消除。在半径 $r$ 的端圈外侧，令 $\pi(z)=rz/|z|$，使用
$$
Q_{\rm ext}(z)=2Q(\pi(z))-Q(2\pi(z)-z).
$$
接缝上两个取值点都等于 $z$。外侧导数为 $DQ(z)(2D\pi-(2D\pi-I))=DQ(z)$。[ShapeReflection](../bridge/ShapeReflection.lean) 证明导数一致及闭集上的拼接。[ShapeBand](../bridge/ShapeBand.lean) 验证两端反射取值点仍在原环带内。[ShapeCut](../bridge/ShapeCut.lean) 再用支撑位于半径 $A$ 以内的光滑函数截断。整个闭柱上的参数公式保持不变。没有扩大临界解析带宽。

## 7. 同一装置上的解族与坐标变换

[Motion](../lean/Motion.lean) 使用紧支撑及算子范数连续性，证明充分小的参数给出全平面 $C^1$ 微分同胚。[ShapeAct](../bridge/ShapeAct.lean) 同时编码形状、反向角移和末端平移。平移截断在两壁为零，在末端为一。随形状旋转参数并反向旋转实空间坐标，原来的角变量变成 $\theta-t$。[ShapeHome](../bridge/ShapeHome.lean) 将形变与参考形变的逆复合，所以基点对应恒等变换。

[Stage](../lean/Stage.lean) 取全部障碍位于半径 $B$ 以内。入射提升截断 $\delta$ 在半径 $B+1/4$ 以内为 $-1$，到 $B+1/2$ 为零。内回传的截断区间为 $[B+1,B+3/2]$，另两带为 $[B+3,B+4]$ 和 $[B+5,B+6]$。物理子域取到 $B+19/4$，用于平面唯一延拓的重合区间是 $[B+17/4,B+9/2]$。这一选择保持每个所需的严格间隙。

[MotionMatrix](../lean/MotionMatrix.lean) 把位移导数写成 $L^\infty$ 矩阵，逐项检验几乎处处一致。[ShapeCoeff](../bridge/ShapeCoeff.lean) 给出参数解析性和正行列式条件。为使坐标在全平面有界，在半径 $B+6$ 外用径向投影。该修改不影响物理子域，且装置外的位移导数始终为零。

[Site](../bridge/ShapeSite.lean) 的输入包括固定孔集、界、充分小的形状和配置好的非共振穿孔圆盘。对这些输入，[build](../bridge/SiteSolve.lean) 在参数邻域构造实解析解族，并保留两条耦合方程和唯一性。[SiteFields](../bridge/SiteFields.lean) 从同一解族推出平面极限场及充分大有限半径的物理子域总场。后者保留[真实空间拼接](../lean/RimRealization.lean)需要的弱方程、外环匹配和返回量。

坐标协变性的核验分为以下三步。

1. [MoveMeasure](../lean/MoveMeasure.lean) 由逆映射的雅可比上界得到推前测度控制。[MoveEnergy](../lean/MoveEnergy.lean) 在稠密子空间上用链式法则和紧支撑 $C^1$ 函数的逼近，再取闭包，证明复合映射把相应的能量空间映满。
2. [MoveForm](../lean/MoveForm.lean) 将能量双线性型写成物理坐标下的同一个积分。[SiteForm](../bridge/SiteForm.lean) 验证带符号提升和有界坐标随变换相容。[MoveRead](../lean/MoveRead.lean) 通过零差值的弱导数控制两组读数。内源项的积分区域与形变支撑相交，但截断在交叠处局部恒定，所有进入交换子的导数为零。
3. [SiteCompare](../bridge/SiteCompare.lean) 对同一传播核参数、同一实体孔集的两组有效坐标使用耦合唯一性。[state_copy](../bridge/SiteCopy.lean) 证明同一个逐点总场也适用于第二组坐标。这避免了从几乎处处相等直接推断边界相等。

[CurveRead](../lean/CurveRead.lean) 从开柱的傅里叶系数等式及通向末端的连续性恢复端点读数。[CurveField](../lean/CurveField.lean) 把这一步用于平移后的末端和未平移的低模态。两种读数均可乘同一个复归一化常数。

## 8. 全部领圈和真实边界

在参考截面采用 $z=c+r\exp(x+it)$。角变量用归一化 Haar 测度。一个周期取半开区间 $(-\pi,\pi]$，从而坐标单射，角测度不超过该区间的 Lebesgue 测度。[LogArea](../lean/LogArea.lean) 在包含参数矩形的紧集上给出正的雅可比下界。[LogDensity](../lean/LogDensity.lean) 先做复指数换元，再复合实等距同构及整体形变。[LogCollar](../lean/LogCollar.lean) 将径向速度限制在开柱上，延零后属于 $L^\infty$。这给出了弱迹读数实际需要的面积与速度条件。

[WarpLayout](../bridge/WarpLayout.lean) 用单独一个指标表示中心分量，其余指标沿用原微盘编号。固定圆盘的外部控制半径取阵列半径加三。微盘的领圈宽度满足 $\exp(2J)=11/10$。由 $r_j<1/4$ 知整个领圈距盘心小于 $3/10$，小于等于盘心到任何其他微盘闭包的距离。主壁的闭柱在整个形变支撑的控制半径内，微盘领圈在外。见 [WarpClear](../bridge/WarpClear.lean)。

[WarpInstall](../bridge/WarpInstall.lean) 逐个构造单位圆盘坐标，安装固定穿孔域。[WarpTube](../bridge/WarpTube.lean) 对全部分量验证内端点、开柱、远端和带符号截断。[WarpCover](../bridge/WarpCover.lean) 将每个边界点拉回实际圆周。逆映射的连续性给出外侧邻域的径向上界，外部条件给出下界。取对数和圆周参数即得局部覆盖。这一步对整个邻域成立。

## 9. 同一孔集与两个物理结论

[WarpAgree](../bridge/WarpAgree.lean) 以共同边界和共同内部点证明两组开盘像相等。转动形状并补偿角度只平移参数。用于末端平移的截断在主盘上恒为零，所有形变在微盘上都等于恒等映射。[WarpBodies](../bridge/WarpBodies.lean) 证明两次辅助变化都保持完整的闭孔集，并用对数半径 $L/2$ 处的点验证两组障碍及其闭包严格嵌套。

[WarpIdentify](../bridge/WarpIdentify.lean) 对平面极限应用外域唯一性，证明总场和原二维解在整个闭柱逐点一致。[WarpProfiles](../bridge/WarpProfiles.lean) 将正则解析曲线转化为满足旋转定理要求的解析截面。这个结论保持为关于壁解析性的蕴含式，供最终零点处使用。[WarpRealizes](../bridge/WarpRealizes.lean) 把具体外问题解、截面和中间纬圈的场值等式接入旋转实现定理。

## 10. 保持临界带宽的三个读数

设 $T=2L$，$d(\sigma)=\min(\sigma,T-\sigma)$。柱内频率 $m$ 的权重含 $e^{|m|d(\sigma)}$。[SpectralRead](../bridge/SpectralRead.lean) 和 [SpectralHeight](../bridge/SpectralHeight.lean) 在两端的形状范数和柱上范数之间建立有界映射。正频率用 $d(\sigma)+\sigma\le T$，负频率用 $d(\sigma)-\sigma\le0$。两式在中间都取等号。形状的六阶控制允许对位置求一次导数，得到五阶系数。

记 $\tau=R^{-1}$，$\mu=(n-2)/2$，$Y$ 为当前柱映射的高度函数，$M_Y$ 为乘以 $Y$ 的算子。[SpectralPotential](../bridge/SpectralPotential.lean) 通过两次作用 $(I+\tau M_Y)^{-1}$ 处理分母。因为基点为恒等算子，逆随所有实参数解析。柱上方程的实系数恰为

$$
 |P'_g|^2\left(1-\mu(\mu-1)\tau^2(1+\tau Y)^{-2}\right).
$$

固定实形状后，柱内的低频和柱末的零阶值都是同一能量解的连续线性读数。[CurveActual](../lean/CurveActual.lean) 在闭柱两端验证代表的取值。[CurveSmooth](../lean/CurveSmooth.lean) 对末端曲线附近的内部总场取有序偏导数。[ArenaLive](../bridge/ArenaLive.lean) 在小平移下比较同一物理场。[ArenaTrace](../bridge/ArenaTrace.lean) 将末端平移参数的导数与这些实际偏导数逐个对应。只对取到的零阶迹使用平移求导，从而避开一般能量函数不具备高阶边界迹的困难。再用切向链式法则和 [SpectralEnd](../bridge/SpectralEnd.lean) 的切向系数恢复六阶末端数据。

[高频截断](../bridge/SpectralCut.lean) 在零形状附近先固定 $K$。记输入的三个读数为系数、低频、末端值。投影读出 $F$ 关于形状、辅助角度和外部参数联合实解析，而形状导数只对第一个变量求取。[input_limit](../bridge/ArenaInputs.lean) 在同一个开球上给出

$$
 \max\bigl(\|F_R(g)-F_0(g)\|,\|DF_R(g)-DF_0(g)\|\bigr)
 \le C R^{-1/2},\qquad g\in B(g_*,\delta).
$$

此处下标零指 $\tau=0$ 和对应的平面回传算子。[jet](../lean/EndLimit.lean) 的第二项是有界线性算子。控制常数可以依赖已固定阵列及维数。形状球没有随 $R$ 缩小，也没有借用额外解析带宽。

## 11. 对同一组参数使用隐函数定理

[SmallDevice](../bridge/SmallDevice.lean) 在上面的形状邻域内选取一套有限阵列，连同实际平面零点和非零增益 $z$。[ArenaMatch](../bridge/ArenaMatch.lean) 把同一组整数参数用于配置形变域和反馈系统，并固定归一化因子 $z^{-1}$。对于每个物理维数，使用这个域构造能量解族。

[ArenaFlat](../bridge/ArenaFlat.lean) 在整个形状邻域内把零参数的柱识别为完整反馈后的平面解。因此可以用实际反馈的可逆导数。[ArenaChart](../bridge/ArenaChart.lean) 将三个读数同时识别为同一个实际场的读数。[ArenaSpin](../bridge/ArenaSpin.lean) 验证角移时的中间值等式。[ArenaPhysical](../bridge/ArenaPhysical.lean) 保留量词的先后次序。先取充分大的半径与充分近的形状，对这对参数才要求存在零角度的一个邻域。隐函数分支的局部唯一性只需这个邻域。

[finite_walls](../lean/WallLimit.lean) 先求投影方程。中间迹唯一可能剩下的标量与第一模径向导数的实部之积为零。这个实部在最终平面装置处非零，并由三个读数的连续性在分支上保持非零。因此每个充分大的有限半径上都有完整零迹。此时才应用角移等式，得到旋转轨道的解析性及两壁的正则性。

[PhysicalPair](../lean/PhysicalPair.lean) 选取一个同时满足物理解和几何结论的有限半径。通过同一场的限制得到大障碍的解，最后旋转缩放。[AllDimensions](../bridge/AllDimensions.lean) 给出无附加假设的主定理。[独立陈述](../lean/check/Neutral.lean) 另由 [Match](../lean/check/Match.lean) 证明。

## English summary

The energy method uses a full auxiliary disk and three separated regions. An interior representative and collar estimates identify the actual continuous wall values. Small translations recover terminal derivatives without taking high-order traces of arbitrary energy functions. The exact weighted coefficient, low modes and terminal data are analytic in the parameters. Their projected observation and its shape derivative converge uniformly on a fixed ball. The planar and finite-radius fields share the chosen apparatus and normalization. Flux, the angular identity and implicit uniqueness then give two regular analytic nodal walls at a finite radius. See the [English guide](lean.en.md) for the proof files.
