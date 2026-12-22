# 外问题反方核查与证明边界

外问题反方审查，2026-12-22。正文逐步列出每一阶段依赖的数学前提，包含两种不同的外边界处理。第 6 节讨论的外圆边界算子属于书面推导。最终形式证明采用辅助圆盘。已构造的各项输入见[从能量解到物理场](energy-to-chart.md)，最终验收见[主定理](../bridge/AllDimensions.lean)及[核验记录](verification.md)。

## 一、三维分离核能否多出一个正则解

单靠原点的通量不能排除正则的齐次项。以下推导同时使用原点和无穷远的信息。[LineID](../lean/LineID.lean)、[LineLimits](../lean/LineLimits.lean)、[LineODE](../lean/LineODE.lean)、[LineRadiation](../lean/LineRadiation.lean) 与 [LineProof](../lean/LineProof.lean) 实现了这条证明。

取 $D>0$，$r=\sqrt{1+t^2}$，$E=Ae^{iDr}$。令

$$
W_U(D)=\int_0^U E/r\,dt,\qquad
J_U(D)=\int_0^U E(iD/r^2-1/r^3)\,dt,\qquad
Y_U=E(D,U)U/r(U).
$$

以 $Dt$ 为原直线坐标，$W_U$ 是截到 $DU$ 的原积分。直接求导给出 $J_U'=-DW_U$，$DW_U'=J_U+Y_U$。端点项 $Y_U$ 一般不趋于零。令 $c_U=Y_U/(ir(U)D)$，则

$$
(W_U-c_U)'=(J_U+c_U)/D,\qquad |c_U|\le |A|/(UD).
$$

由直线积分的尾界，$D|W_U-F|\le 3|A|/U$，其中 $F$ 是该积分极限。结合 $J_U(0)=-AU/r(U)$，在每个有界非负半径区间上 $J_U$ 一致收敛到 $B$，且 $B(0)=-A$。修正后的导数在每个正半径紧区间一致收敛，故 $DF'=B$，$B'=-DF$。

令 $s=t/(r+1)$，有 $s'=1/[r(r+1)]$。分部积分得

$$
J_U-iDW_U=-Y_U/(r(U)+1)-\int_0^U E\,s'\,dt.
$$

故 $|B-iDF|\le 2|A|$。对二维项目采用的对数系数为一的出射解 $h$，$Bh-FDh'$ 为常数。将其写为 $(B-iDF)h-FD(h'-ih)$，用直线积分及 $h$ 的衰减知该常数为零。$h$ 在正实轴不为零，故 $F/h$ 为常数。用原点处 $Dh'\to1$ 得 $F=-Ah$。代入 $A=1/(4\pi)$ 得 $2F=G_2$。

[green_rate](../lean/LineProof.lean) 由此给出各固定维数的标量角积分估计。第十节给出它与真实高维卷积的精确对应。不能从函数值一致收敛直接推出空间导数收敛。

## 二、自由逆、轴与拼接

[weak_green](../lean/WeakGreen.lean) 以紧支撑复值 $C^2$ 测试函数验证 $(-\Delta-1)G_n=\delta_0$。穿孔区域上使用的向量场是 $\varphi\nabla G_n-G_n\nabla\varphi$。其归一化法向通量极限为 $-\varphi(0)$，对应的散度积分为 $+\varphi(0)$。[true_free_inverse](../lean/InverseTest.lean) 给出全空间卷积的逐点方程、二阶连续可微性、统一 Sommerfeld 条件及远场余项。卷积在轴上的正则性来自实际欧氏空间方程，无须在轴上解释奇异共轭势。

[physical_splice](../lean/SpliceTest.lean) 对紧支撑修正 $w$ 和紧支撑 $C^2$ 源 $f$ 要求

$$
(\Delta+1)(u^i+w)=f,\qquad u^i+w+G_n*f=0\ \text{于障碍边界}.
$$

在原文记号下 $f$ 是第二环源 $Bw$ 的物理提升，紧支撑修正则对应 $(1-\chi)w-\alpha z$ 的逆共轭。它们须分别验证假设。辅助问题的一般 $H^1$ 解不足以直接给出这样的源。若辅助弱解存在，第二环的略大邻域不与第一环和障碍相交，右端在那里消失，系数光滑。局部椭圆正则性及光滑截断给出光滑紧源。其支撑与旋转轴有正距，可以在轴附近延零。第九节核验了经典场的旋转提升，具体弱解的局部正则性见 [InteriorSolution](../lean/InteriorSolution.lean)。

## 三、弱形式可以避开分离核的空间导数

以下是对原文附录 A 的等价改写。记 $P=-\Delta-1$，$m=1-\alpha$，$B=[P,\chi]$。选一个闭第一环 $A_1$，使 $\operatorname{supp}\nabla m$ 严格包含在其内部。取未知量 $v=z|_{A_1}\in C(A_1)$，其中 $z=\mathcal R_R Bw$。在弱形式中设置 $Jv=-[P,m]v$，边界数据分量为零。对测试函数 $\eta$ 有

$$
\langle Jv,\eta\rangle
=-2\int_{A_1} v\nabla m\cdot\nabla\bar\eta
-\int_{A_1}v\Delta m\,\bar\eta .
$$

这是由 $-[P,m]v=2\operatorname{div}(v\nabla m)-v\Delta m$ 得到的。系数在环边界附近为零，故无边界项。Cauchy–Schwarz 给出
$\|Jv\|_{(H^1)^*}\le |A_1|^{1/2}(2\|\nabla m\|_\infty+\|\Delta m\|_\infty)\|v\|_\infty$。

写 $K_R w=-(\mathcal R_R Bw)|_{A_1}$。方程为 $A_R w-Jv=b_R$，$K_R w+v=0$。在二维基点，令 $w=A_*^{-1}Jv$。分布支撑分离给出 $\chi Jv=0$，故 $P(\chi w)=Bw$。由二维全空间出射唯一性，$\mathcal R_\infty Bw=\chi w$，它在第一环为零。于是 $K_\infty A_*^{-1}J=0$，边界驱动的基态也满足同一消去关系。有限半径的真实解满足 $v=z|_{A_1}$，代回即得原式 (18) 的源项抵消。分离使这个实际 $v$ 光滑，即使求逆时允许一般连续函数也无妨。

[operator_rate](../lean/RingOperator.lean) 在核差积分表示及 $\|Bw\|_1\le b\|w\|_E$ 下证明 $\|K_R-K_\infty\|\le Cb/\sqrt R$。这里第二环的 $B$ 是光滑系数一阶算子，有限面积和 Cauchy–Schwarz 足以提供上界。对应算子和出射唯一性见 [SiteSolve](../bridge/SiteSolve.lean) 和 [PlanarUnique](../bridge/PlanarUnique.lean)。常规 $L^2$ 源版本若坚持直接估计 $[P,m]z$ 的 $L^2$ 范数，仍需要空间导数界。

## 四、为何端点迹不能直接从一般能量解读出

一般 $H^1$ 函数的迹没有 $H^s$ 控制。以平直领圈的 $N^{-1/2}e^{-N|t|}e^{iN\theta}$ 为例，能量范数一致有界，中心迹的 $H^s$ 范数与 $N^{s-1/2}$ 同阶。因此不能把 [coupled_collision](../lean/Exterior/CoupledLimit.lean) 中的解析读出直接解释成任意 $H^1$ 输入的高阶迹。

改用带平移参数的联立解。在较小领圈，物理坐标为 $F+h$，若平移保持实际问题不变，则由唯一性得到拉回解就是同一物理场在 $F+h$ 处的取值。局部光滑性允许识别平移导数。先对每阶平移导数取有界的 $L^2$ 迹。设 $Z_\nu$ 是物理导数的端点迹。由切向链式法则，

$$
\partial_\theta Z_\nu=\Gamma'_1 Z_{\nu+e_1}+\Gamma'_2 Z_{\nu+e_2}.
$$

在阶 $q=0$ 使用 $H^1\times L^2\to L^2$，其余阶用 $H^q$ 代数。已知第 $q$ 阶的 $Z_\nu$ 与其切向导数，将二者相加，在已吸收 Sobolev 权重的坐标中乘以 $\sqrt{1+m^2}/(1+im)$ 就给出第 $q+1$ 阶坐标。该乘子模长恒为一，零模同样成立。[tower_coeff](../lean/EndTower.lean) 证明此递推恢复系数，[projected_limit](../lean/EndLimit.lean) 在平移解、切向量、低模和势系数的解析依赖下给出临界空间中值与形状导数的统一 Lipschitz 估计。这里把逆半径和分离算子看成独立参数，不要求真实半径曲线在无穷远解析。

在实际应用中，读出可先由整个平移解族构造，再忽略读出函数的任意额外能量输入。沿真实解图的相等性来自唯一性。第十二节完成切向链式法则的 Fourier 识别。具体迹算子、平移恒等式及三项输入与物理场的一致性依次见 [TracePull](../lean/TracePull.lean)、[ArenaLive](../bridge/ArenaLive.lean) 和 [ArenaChart](../bridge/ArenaChart.lean)。

## 五、前三项检查的适用范围

到此为止，只用分离核与端迹估计无法判定高维命题。还必须给出固定域外问题的可逆性、弱解与第二环物理源的对应、二维最终反馈的实例化和物理几何。在内壁解析性论证中还要把有限半径的辅助旋转作用与同一物理域的重参数化逐点对接。[能量解说明](energy-to-chart.md)列出这些步骤及它们的先后依赖。

## 六、基点可逆性与消去恒等式的独立检验

这一节补充书面证明。记 $\Omega$ 为包住全部障碍的外圆内去掉障碍闭包所得的连通域。取 $E=H^1(\Omega;\mathbb C)$，取 $V$ 为在障碍边界上零迹的子空间，作实 Hilbert 空间。实际弱方程使用下式的实部：

$$
a(u,\eta)=\int_\Omega(\nabla u\cdot\nabla\bar\eta-u\bar\eta)
  -\int_{\partial B_b}(T_bu)\bar\eta.
$$

边界积分按对偶理解。由于 $i\eta$ 仍是允许的测试函数，实方程保留整个复方程。在二维固定版本的 NicholsonDtN 模块中，圆上出射径向模的对数导数 $\lambda_m$ 满足
$\Re\lambda_m<0$，$\Im\lambda_m>0$，$|\lambda_m|\le C_b(1+|m|)$。这里须用同一圆半径和外法向，验证每个模式满足该模块的出射模假设。在这个前提下，$T_b:H^{1/2}\to H^{-1/2}$ 有界。向实部加两倍质量项后，二次型至少等于 $\|u\|_{H^1}^2$。质量项经 $V\hookrightarrow L^2$ 分解，所以由 Rellich 紧嵌入得到紧性。各障碍与外圆分离，迹定理和局部延拓给出障碍迹的满射性。

对零边界数据和零右端，取 $\eta=u$，虚部为零意味着
$\sum_m\Im\lambda_m\,|\widehat u_m(b)|^2=0$。所有外圆模均为零。自然边界条件给出弱外法向导数也为零，因此可跨外圆延零。延拓后满足同一常系数 Helmholtz 方程，内部解析性和连通性推出恒零。整个推理只使用外圆和连通域，不需排除任何内部特征值。

[with_trace](../lean/WeakInverse.lean) 从强制性、紧性、迹满射及齐次唯一性推出有界逆。该 Lean 结果使用实 Hilbert 空间上的 Lax–Milgram 定理和紧算子的 Fredholm 择一定理。上段中的特定域 Sobolev 迹、紧嵌入、DtN 识别和延零唯一性仍是书面步骤。

### 不使用全空间出射唯一性检验消去

令 $z$ 在第一环，$G_z(X)=G_2(|X-z|)$。取 $\bar\eta=\chi G_z$，它在第一环、障碍和奇点的邻域恒为零，所以是合法测试函数，并且第一环弱源在此测试下消失。由弱方程得 $a(u,\eta)=0$。将导数从 $u$ 移到 $\chi G_z$。障碍边界贡献为零。外圆附近 $\chi=1$，且 $\partial_\nu G_z=T_bG_z$。由于 $\lambda_{-m}=\lambda_m$，在无复共轭的双线性配对下

$$
\int_{\partial B_b}(T_b u)G_z
=\int_{\partial B_b}u\,T_bG_z .
$$

先对有限 Fourier 和验证，再用 $T_b$ 的有界性延拓。这里用的是转置对称性，不要求出射 DtN 自伴。外圆贡献恰好抵消。因此

$$
0=\int_\Omega u P(\chi G_z)
 =\int_{\mathcal A_2}u[P,\chi]G_z
 =-\int_{\mathcal A_2}G_z[P,\chi]u .
$$

最后一步只对紧支撑于第二环内部的 $\nabla\chi$ 作分部积分。两项之和等于 $-2\operatorname{div}(uG_z\nabla\chi)$ 的积分，$u\in H^1$ 足够。这个证明对任意障碍 Dirichlet 数据同时成立，因此涵盖零数据和给定入射。它说明 [shell_family](../lean/WeakSolve.lean) 的 planar 前提可由弱方程推出，最终 Lean 证明改用完整圆盘消去，避开了这一步的外圆边界配对。

## 七、从解析解族到临界观察量

[ShellGeometry](../lean/ShellGeometry.lean) 以两个给定的闭圆环构造位置与距离界。[ShellTransfer](../lean/ShellTransfer.lean) 构造连续核到算子的有界线性映射，[ShellPair](../lean/ShellPair.lean) 用第二环的 $L^1$ 源实现积分配对。取负号是为了与 $K_R u+v=0$ 一致。[WeakCut](../lean/WeakCut.lean) 给出了从函数值和弱导数到源及实对偶泛函的映射，测试场采用共轭后的值与导数。这里只要求三项局部限制连续进入 $L^1$。实际 $H^1$ 空间在有限面积环上满足此界。

[shell_family](../lean/WeakSolve.lean) 不输入任何有限大半径的逆、解族或导数收敛，输出解析联立解和每个固定阶的导数误差界。[critical_limit](../lean/PhysicalLimit.lean) 将含平移变量的解析族传递到临界空间，给出统一 $C^1$ 收敛速率。真实的能量解需先加入入射提升并作固定归一化，提供低模读取、零阶端点迹以及势和切向量的解析映射。递推与实际 Fourier 系数的一致性依赖第四节所列链式法则。两个定理的抽象空间由同一[物理装置的输入](../bridge/ArenaInputs.lean)实现。

## 八、二维反馈的导数是否真的存在

二维输入给出反馈算子 $T(g)$ 关于形状的 Lipschitz 界。仅凭此界不能对 $T$ 求导。以下推导只对物理投影测量 $F$ 求导。固定每一个有限阵列，$F$ 的可微性可单独用固定域变形及临界迹构造证明。此处须对同一归一化和同一投影作识别。

设 $v=f+T(x)v$，对相邻的 $y$ 有 $u=f+T(y)u$。在形状球上设 $\|T\|\le t\le1/2$，$\operatorname{Lip}T\le t$。两式相减给出

$$
\|u-v\|\le 2t\|v\|\|y-x\|.
$$

在 $(0,v_0)$ 附近令 $C$ 为 $S$ 的局部 Lipschitz 常数。由 $F(y)=S(y,u)$ 和 $F(x)=S(x,v)$ 得

$$
\|[F(y)-S(y,v)]-[F(x)-S(x,v)]\|
\le 2Ct\|v\|\|y-x\|.
$$

若 $F$ 在 $x$ 可微，沿任意单位方向取差商极限，就有
$\|DF(x)-D_1S(x,v)\|\le 2Ct\|v\|$。这个步骤无需求出 $u$ 或 $T$ 的形状导数。[feedback_lipschitz](../lean/FeedbackLip.lean) 证明了误差控制和可逆性。[feedback_select](../lean/FeedbackSelect.lean) 使用同一入射球上的收缩映射同时构造选定的反馈解和相邻形状所需的解。

在先取大 $M$、后取大 $N$ 的次序下，$t=B(M)C(M)/\sqrt N$ 趋零，$f$ 与 $v_0$ 的距离由 $C_0/M+e_M(N)$ 控制。因此 $v\to v_0$，$x=\mathcal G(v)\to 0$。由可逆算子的开性，充分大且有限的阵列在最终反馈解处有可逆投影导数。[array_nondegenerate](../lean/FeedbackArray.lean) 的结论允许 $N$ 的阈值和盘组数据空间变化。其前提包括二维固定入射的可逆导数、阵列界、完整投影可微、邻域内的物理场识别。不能把这些前提从结论中省略。

## 九、局部方程和真实散射场的连接

在本节 $n$ 指总维数，Lean 的 [AxisLap](../lean/AxisLap.lean) 以横向维数为参数，因而其中的总维数写成 $n+1$。在离轴处，轴对称函数 $U(x,\rho)$ 的欧氏拉普拉斯等于
$U_{xx}+U_{\rho\rho}+(n-2)U_\rho/\rho$。由各坐标直线上的二阶导数求和得到这个公式，再代入实次幂的导数，得到

$$
(-\partial_x^2-\partial_\rho^2-1+
\tfrac{(n-2)(n-4)}{4\rho^2})(\rho^{(n-2)/2}U)
=\rho^{(n-2)/2}(-\Delta_n-1)U .
$$

常因子 $R^{-(n-2)/2}$ 不影响此等式。径向平移 $y=\rho-R$ 不影响偏导。程序中的局部方程使用 $\rho$ 和未除以 $R$ 的权重。[local_transport](../lean/AxisSource.lean) 利用乘积形式验证了交换子的变换。

在物理坐标中记 $P=-\Delta_n-1$，$C_c u=[P,c]u$，取 $\beta=1-\chi$，$f=-C_\beta w$，$z=G_n*f$。若内区 $Pw=C_\alpha z$，则

$$
P(\beta w-\alpha z+z)
=(\beta-1)C_\alpha z-\alpha f.
$$

在每一点的邻域中，$\beta$ 恒为一或 $\alpha$ 恒为零，故两项都消失。障碍边界上 $\alpha=\beta=1$，远处二者同时为零。另加同一个平面波即可验证总场。[two_cutoffs](../lean/CutField.lean) 从这些局部条件得到完整的 solves 断言。对 $C^4$ 外截断，源的 $C^2$ 正则性只用到了外截断非常值处 $w$ 的 $C^3$ 正则性。物理辅助场在内区外部仍须 $C^2$ 且连续达到障碍边界。

[AxisSymmetry](../lean/AxisSymmetry.lean) 用正交反射和体积测度的不变性验证了真实自由卷积的轴对称性。[AxisRead](../lean/AxisRead.lean) 对第二环源证明这一对称性，并沿固定方向读取返回场。[axis_field](../lean/AxisField.lean) 直接用该读取定义返回场，推出旋转恢复的恒等式、返回场的正则性和拼接结论。它的输入依然包含内区的具体子午面方程和迹，不能用它直接代替弱解到经典解的证明。

[unit_axis_iff](../lean/ScaleWave.lean) 在原始物理定义上证明了任意波数、任意方向的命题与逐维单位波数轴向命题等价。令 $O d=e_1$，取 $x\mapsto kOx$ 的原像障碍，散射场为 $s(kOx)$，复远场为 $k^{-(n-1)/2}F(Oe)$。变换保留局部解析定义函数、非零微分、外域连通、闭包分离及分量的乘积拓扑。轴向情形由 [PhysicalPair](../lean/PhysicalPair.lean) 及 [ArenaMatch](../bridge/ArenaMatch.lean) 提供。

## 十、真实卷积的角向降维

本节记总维数为 $m+2$，其中 $m\ge1$。在两个轴向坐标 $x,s$ 和正横向半径 $a,b$ 处，令

$$
D=\sqrt{(x-s)^2+(a-b)^2},\qquad h=\sqrt{ab}.
$$

[physical_return](../lean/MeridianReturn.lean) 对任意连续紧支撑轴对称物理源 $f$ 证明了下式。记 $\hat f(s,b)$ 为沿一个固定方向的截面读取，$z=G_{m+2}*f$，$R$ 只用于将高度改写为 $a-R,b-R$。

$$
(\sqrt a)^m \hat z(x,a)=
\int_{\mathbb R}\int_0^\infty
(\sqrt b)^m\hat f(s,b)\,
K_{m+2,R}(D,a-R,b-R)\,db\,ds.
$$

1. [VolumeSplit](../lean/VolumeSplit.lean) 保留轴坐标和观测点横向半径方向的坐标 $t$，把剩下的 $m$ 个坐标按模长 $u$ 积分，得到 $|S^{m-1}|u^{m-1}du$。在三维中这个面积是 $2$。
2. [HalfPolar](../lean/HalfPolar.lean) 令 $t=b\cos\phi,\ u=b\sin\phi$，在正半平面积分。测度变为 $|S^{m-1}| b^m\sin^{m-1}\phi\,db\,d\phi$，$0<\phi<\pi$。
3. [AngleExact](../lean/AngleExact.lean) 和 [FiberKernel](../lean/FiberKernel.lean) 将 $\phi$ 换成 $2\theta$，距离平方变为 $D^2+4h^2\sin^2\theta$，利用 $2h^m\sin^{m-1}(2\theta)=2h(2h\sin\theta\cos\theta)^{m-1}$ 得到早先估计的同一个核。共轭因子来自 $(\sqrt a)^m b^m=h^m(\sqrt b)^m$。
4. [VolumeReturn](../lean/VolumeReturn.lean) 使用真实自由卷积的绝对可积性作 Fubini 分解。[FiberBounds](../lean/FiberBounds.lean) 对每个 $s\ne x$ 由距离下界 $|x-s|$ 和源的紧支撑证明两次换元所需的可积性。可以略过零测的 $s=x$ 截面。这里没有对角线上可能发散的单个角积分取极限。

因此核的常数和角向测度已经匹配。为了直接代入 [zero_family](../lean/ZeroExterior.lean)，需在实际弱解上识别第二环截断导数，把零延拓后的积分改写成给定闭环测度上的积分，并证明第一环方程的弱解具有所需的经典代表。

## 十一、用零迹空间设置辅助外边界

这一节给出替代第六节外圆 DtN 的推导。取 $V=H^1_0(\Omega)$，在固定参考域同时对障碍和外圆施加零迹。实内积取复 $H^1$ 内积的实部。以下计算先写在实际子午坐标，再以形状和局部平移的双 Lipschitz 变形拉回。所有过渡环处变形恒等。

### 构造和符号

将截断势支撑在第二环以外的一定距离内。另取两个依次更远且闭包分离的环，在其上分别使 $\gamma$ 和 $\eta$ 从零升到一。最外层留有邻域使两者均为一，取外圆半径 $b$ 再大一些。入射提升 $\ell$ 为负入射波乘内截断，在全部障碍和中心柱附近等于负入射，在第一环前消失。令

$$
u\in V,\quad z_3=G_2*[P,\gamma]u,\qquad
w=u+\ell+\eta z_3 .
$$

第三环支撑与 $\eta$ 的非零区分离。在 $\eta$ 的非零区，势为零且 $Pz_3=0$。所以 $P(\eta z_3)=[P,\eta]z_3$。若 $a$ 表示拉回的 $P+Q_{\rm cut}$，$J_m=-[P,m]$，$m=1-\alpha$，则

$$
(a-D)u=-(P+Q_{\rm cut})\ell+J_m v,\qquad
Du=-[P,\eta]\bigl(G_2*[P,\gamma]u\bigr).
$$

这是弱等式。交换子的弱作用将导数移到测试函数上，故 $D$ 中只需外领圈处 $z_3$ 的函数值。由 [compact_transfer](../lean/CompactShell.lean)，即使输入只连续映入环上 $L^1$，连续核仍给出到连续函数空间的紧算子。证明使用连续核截面在一致范数下的连续性和 Arzelà–Ascoli 定理。由此 [correction_compact](../lean/ZeroExterior.lean) 得到 $D$ 紧。原文的两个过渡环和真实高维自由逆不变。

### 为什么不会产生伪解

给定 $u$ 满足上式，令 $q=\gamma w-z_3$。在障碍区向内延拓时直接把 $\gamma w$ 延零。由源和系数的支撑关系，

$$
P(\gamma w)=\gamma Pw+[P,\gamma]w=[P,\gamma]u=Pz_3.
$$

在外圆附近 $q=u$，因此 $q\in H^1_0(B_b)$，且 $Pq=0$ 于整个球。选 $b$ 避开完整圆盘的 Dirichlet 共振，就有 $q=0$，于是 $w=z_3$ 于外领圈。这一步取完整圆盘的谱，与障碍的内特征值无关。构造不要求 $u$ 在外圆外作 Helmholtz 延拓。

[avoid_radius](../lean/AvoidRadius.lean) 在可分实 Hilbert 空间证明半径选择。将完整圆盘缩至单位圆盘，质量型记为 $m_0$，共振向量满足 $\langle v,w\rangle_{H^1}=(1+b^2)m_0(v,w)$。不同正半径的单位共振向量互相正交，故只有可数多个坏半径。实际圆盘的缩放和弱方程仍需实例化。对第三环源，$H^1$ 足以使交换子属于有界支撑的 $L^2$，二维基本解及其一阶导数局部可积。局部截断后用 Young 不等式即得 $z_3\in H^1_{\rm loc}$，所以以上等式在弱意义下合法。

### 平面消去和形状导数

在零逆半径处，令边界提升和第一环源均为零，则 $w$ 是真实二维齐次外问题的出射解。由唯一性 $w=0$。在第三环上 $u=w$，从而 $z_3=0$，再得 $u=0$。在允许非零提升或第一环源时，取原来的外截断 $\chi$。由于 $P(\chi w)=[P,\chi]u$ 且 $\chi w$ 出射，平面全空间唯一性给出 $\chi w=G_2*[P,\chi]u$，在第一环恒零。这个消去对邻近形状及局部平移都成立。第一环源在弱空间中允许含有一阶导数，乘上 $\chi$ 时仍为零。

基点的 $a$ 加两倍质量项后强制。这里取基点本身为参考域，或使用拉回后的质量和一致椭圆下界。零延拓的 Rellich 紧嵌入和 $D$ 的紧性使 Fredholm 论证适用。[zero_family](../lean/ZeroExterior.lean) 给出平面邻域方程、有限半径联立方程和解析解族。[zero_critical](../lean/ZeroCritical.lean) 将同一解族的平移参数导数用于端点恢复，推出临界范数的局部一致形状导数估计。由于 $\ell$ 在整个中心柱等于负入射，那里 $u$ 就是变换后的总场。固定复归一化可并入迹和低模读取。

上述两个 Lean 定理的输入仍包括具体 Hilbert 空间与弱型、拉回解析性、紧质量项、强制性、齐次唯一性和邻域消去。前文证明了外领圈修正的紧性及一个抽象避共振引理。第十四至十五节给出它们与实际弱解上的分布恒等式的对应。这个改写消除了人工外圆的 DtN 和非齐次迹满射要求，中心柱的迹与切向导数问题依然存在。

## 十二、经典柱解与物理中间壁

[CircleTrace](../lean/CircleTrace.lean) 用分部积分证明切向导数的 Fourier 系数为 $im$ 乘原系数。以切向量的绝对可和系数控制积分与级数的交换，再应用第四节的递推。[terminal_curve](../lean/PhysicalWall.lean) 将这个等式用于参数曲线 $p$ 上的物理偏导族。入口是零阶迹的 Fourier 系数，以及沿曲线的可微性、连续性和切向量数据。它没有假设输出已具有目标高阶带宽。[ArenaTrace](../bridge/ArenaTrace.lean) 证明弱解族的平移导数确实给出这些偏导的零阶迹。

[ClassicalColumn](../lean/ClassicalColumn.lean) 处理周期经典柱方程，允许实势随两个变量变化。在闭柱上用连续性给出一致低阶界，在开柱内逐模求导，并在角变量两次分部积分。势的展开给出卷积项。系数、低模及末端迹满足相应识别后，得到柱问题的列数据。[MiddleField](../lean/MiddleField.lean) 将连续周期函数移到圆群上，由 Fourier 重构得到中间圆上的逐点等式。复共轭对称来自实势。

[trial_from_cylinder](../lean/PhysicalWall.lean) 仍要求同一个经典柱解的两端条件、系数可容许性、横截性、内障碍的真实散射解、严格嵌套、增添边界上的物理场对应关系，以及中间壁为零时的几何结论。它证明这些条件足以构造试解。尤其不能以一个任意柱解替代 [zero_critical](../lean/ZeroCritical.lean) 生成的弱解，再套用临界估计。

本节引用的局部 Fourier 计算改编自固定二维版本 ecb4057 的 Oscillation、RegularRadial、RegularPolar、RegularSeries、WallModes 与 WallModesODE。它们与直接导入的 21 个二维文件分别核对。这里没有调用二维终局反例声明。

## 十三、实际零边界能量空间与环积分

取任意有界开集 $\Omega\subset\mathbb R^2$。令 $H$ 为光滑函数三元组 $(f,\partial_1 f,\partial_2 f)$ 在全平面三个复 $L^2$ 的直和中的闭包，要求 $\operatorname{supp} f\subset\Omega$ 且支撑紧。标量域取实数。代码用 Schwartz 函数和拓扑支撑，因 $\Omega$ 有界这正是上述测试类。[EnergySpace](../lean/EnergySpace.lean) 给出 Hilbert 空间和限制算子。[EnergyMass](../lean/EnergyMass.lean) 对 Schwartz 测试函数分部积分，再用闭包和稠密性证明第二、三项是第一项的弱导数，且第一项唯一决定整个三元组。这一构造无需给每个边界分量预设迹算子。

### 紧性与质量项

[EnergyFreq](../lean/EnergyFreq.lean) 使用 Fourier 相位 $e^{-2\pi i x\cdot\xi}$。设 $\sup_{|\xi|\le M}|\widehat f(\xi)|\le a$，则

$$
 M^2\|f\|_2^2\le |B_M|M^2a^2+
       \|\partial_1f\|_2^2+\|\partial_2f\|_2^2.
$$

高频上用 $M^2\le (2\pi)^2|\xi|^2$，低频直接积分。由 [EnergyLow](../lean/EnergyLow.lean)，对支撑包含于固定紧集 $K$ 的函数族，$\|f\|_1\le |K|+\|f\|_2^2$，故 $\|f\|_2\le 2$ 时，频率球上的限制族一致有界。两频率处差值由相位在 $K$ 上的一致距离乘 $\|f\|_1$ 控制。相位作为取值于 $C(K)$ 的映射连续，Arzelà–Ascoli 给出低频限制族全有界。

[EnergyTotal](../lean/EnergyTotal.lean) 取 $M=10/\varepsilon$，再选 $a$ 使右端第一项加 $32$ 严格小于 $M^2\varepsilon^2$。对光滑能量二球中的两个函数之差，两项导数范数平方和至多 $32$。因此低频有限网给出全平面的 $L^2$ 有限网。闭包中单位球的每个元素都由光滑二球逼近。[rellich](../lean/EnergySpace.lean) 于是得到紧嵌入 $J:H\to L^2$。

令 $m(u,v)=\langle Ju,Jv\rangle_{L^2,\mathbb R}$。在不变形、零逆半径处，[helm_apply](../lean/EnergyMass.lean) 验证实双线性型

$$
 a_0(u,v)=\sum_{j=1}^2\langle\partial_j u,\partial_j v\rangle_{L^2,\mathbb R}-m(u,v).
$$

作为到实对偶的算子，$2m$ 紧，$a_0+2m$ 恰为能量内积，强制常数为一。这个计算没有证明 $a_0-D$ 的核为零。外领圈修正 $D$ 见第十一节。

### 对接联立系统

[EnergyBand](../lean/EnergyBand.lean) 把全平面三项限制到紧环，使用面积测度和 $L^2\to L^1$ 估计。对偶端取复共轭，源端保持原值。[energy_critical](../lean/EnergyCritical.lean) 在这个空间上应用第十一节的定理。外领圈修正从第三环到第四环，主回传则从第二环到第一环，两处核的观测与源变量顺序已分别指定。紧质量项、强制性、局部限制和领圈修正紧性不再作为该定理的外部假设。

[EnergyShift](../lean/EnergyShift.lean) 由体积保持坐标、Fubini 和平移不变性将半平面积分移到环上。[measured_return](../lean/EnergyReturn.lean) 设物理维数 $N=p+2$，源 $f$ 为连续紧支撑轴对称函数，正半平面内平移后的支撑位于第二环。记 $f^\sharp(s,y)=(\sqrt{R+y})^p f(s,(R+y)e)$。若 $f^\sharp=A[P,\chi]u$ 在第二环几乎处处成立，则第一环上

$$
 (G_N*f)^\sharp(w)=A\int_{A_2}K_{N,R}(w,y)\,[P,\chi]u(y)\,dy.
$$

这里 $A$ 可吸收 $R^{p/2}$ 以及归一化常数。证明没有从 $H^1$ 直接断言源光滑，源等式和支撑在[实际出射场](../lean/PhysicalScatter.lean)中核对。

### 从充分条件到实际装置

要应用上述结果，须给出参考域的实际形变、提升和系数，证明其基点型确为 $a_0$、解析性、齐次核平凡性及整个邻域内的平面消去。此外还须有物理弱解在各环和中心柱的正则性与迹、同一二维阵列的导数识别及有限半径的几何实现。第十四至十六节讨论相应的数学问题。实际代入及联合求解分别见 [SiteSolve](../bridge/SiteSolve.lean) 和 [ArenaMatch](../bridge/ArenaMatch.lean)。

## 十四、圆盘消去的独立核对

第十一节引入人工外边界。这里直接检验一个可能的失败情形。若完整圆盘在频率一处有 Dirichlet 特征函数，则仅凭齐次方程与外圆零迹，不能断言辅助余项为零。用 [disk_inverse](../lean/DiskInverse.lean) 选外圆半径 $b$。在单位圆盘上的实际能量空间，Lean 给出的同构是

$$
 A_b(u,v)=\int_{B_1}\operatorname{Re}\bigl(\nabla u\cdot\nabla\bar v-b^2 u\bar v\bigr).
$$

给定任意下界，均有更大的正 $b$ 使 $A_b$ 为有界同构。证明使用第十三节的紧质量项，先以可分性和质量型对称性排除不可数多个共振半径，再由紧扰动的 Fredholm 结论得到满射。令 $x=bX$，二维梯度项的 Jacobian 因子恰好抵消，质量项乘 $b^2$。故这正是物理半径 $b$ 的形式。该变量替换在这里是书面推导。

### 只对光滑逼近使用全盘卷积

记 $B_\lambda=[P,\lambda]$。$\chi,\gamma,\eta$ 分别在第二、第三、第四环从零升到一。三环相互分离，$\gamma$ 从截断势支撑之外才开始上升。取有界穿孔域上的任意 $u\in H^1_0(\Omega)$。设 $f=B_\gamma u$，延零后 $f\in L^2(B_b)$。仅在与第三环分离的区域定义 $Z=G_2*f$，包含第一环、第四环和圆盘外部。它在这些区域的紧子集上随 $u$ 连续取值于连续函数空间。

在完整圆盘上解

$$
 P W = f - B_\eta Z,\qquad W\in H^1_0(B_b).
$$

右端取弱意义。第一项在 $L^2$ 中有界，第二项按第三节的分部积分公式只读第四环的 $Z$，故总和在 $H^{-1}$ 中有界。取光滑紧支撑 $u_j\to u$。其 $f_j$ 光滑紧支撑，$Z_j=G_2*f_j$ 在全平面满足经典方程。因 $\eta f_j=0$，

$$
 P\big((1-\eta)Z_j\big)=f_j-B_\eta Z_j.
$$

左侧括号内的场在外圆附近恒零。由同构，$W_j=(1-\eta)Z_j$。右端在 $H^{-1}$ 收敛，故 $W_j\to W$ 于 $H^1_0(B_b)$。在第一环上 $W_j=Z_j$ 且 $Z_j$ 一致收敛到 $Z$，因而 $W=Z$ 几乎处处。完全相同的论证适用于任意与第三环分离的紧内领圈上 $W=(1-\eta)Z$ 的识别。无需对一般 $L^2$ 源预先使用奇异积分的梯度估计。

### 为什么真实解给出第一环零值

对第十一节的联立方程，在 $\gamma$ 非零区域内，形变为恒等、势和入射提升为零，第一环驱动也为零。因而 $Pu=-B_\eta Z$。乘以 $\gamma$ 并穿过障碍延零后，

$$
 P(\gamma u)=B_\gamma u-\gamma B_\eta Z=f-B_\eta Z
$$

为全圆盘上的弱等式，且 $\gamma u$ 属于零迹空间。因此 $W=\gamma u$。第一环上 $\gamma=0$，故 $Z=0$ 几乎处处。可把观测集合从第一环扩大到包含它的闭圆盘，仍与第二环有正距。连续函数在此闭圆盘上的面积测度下几乎处处为零，即处处为零。

最后核对第二环回传。只在平面极限令 $\beta=\chi-\gamma$。它有紧支撑，位于无源且无势的环形区域。对第一环每个 $x$，$G_x(y)=G_2(|x-y|)$ 在此区域光滑且 $PG_x=0$。弱方程允许用 $\beta G_x$ 测试，实对偶约定下分别使用所需的共轭测试函数及其虚数倍。因此

$$
 0=\int u\,P(\beta G_x)=\int u\, B_\beta G_x
 =-\int G_x\, B_\beta u .
$$

最后一个等号用实截断交换子的形式反对称性，积分不含复共轭。于是第二环与第三环的两次平面回传完全相等。这个证明只用到了外环区域的方程，对零边界数据和入射提升两种情形同时成立。在有限半径处没有把第二环和第三环合并，此时 $\chi$ 变动处仍可有势。

[DiskObservation](../lean/DiskObservation.lean) 证明了由光滑类上的圆盘恒等式向能量闭包延拓的步骤，以及从圆盘解读出零值的充分条件。最终采用三过渡带的实现，弱乘积公式与平面消去分别见 [EnergyMask](../lean/EnergyMask.lean) 和 [PlanarReturn](../lean/PlanarReturn.lean)。此节处理第一环消去，不代替真实穿孔外域的齐次唯一性。

## 十五、弱解何时足以给出经典物理场

以下是对第十一节方案的书面推导。所有弱等式都在实际子午面坐标中解释。这里假设已经把形变后的参考域方程拉回这一坐标，障碍外域连通，截断与边界满足前述支撑条件。下文不把这些假设计入 Lean 的已证成果。

### 齐次核平凡性可以不用障碍边界的法向导数

取平面基点的零提升和零第一环源。第十四节证明在第四环之后、外圆之前 $u=(1-\eta)Z$，并且这个等式也成立于第三环与第四环之间的开领圈。令 $w=u+\eta Z$，其中只在 $\eta$ 非零处使用 $Z$，于是可在外领圈接成 $w=Z$ 并继续到无穷远。$Pw=0$ 以分布意义成立，且障碍上为零迹。因第三环上的 $f$ 有界支撑且属于 $L^2$，亦属于 $L^1$，核的远区估计给出

$$
 \sqrt r\,|w|=O(1),\qquad \sqrt r\,|\partial_r w-iw|=o(1)
$$

且关于方向一致。这里不需要先在源的支撑上证明卷积光滑。

在任一内部小球附近，取光滑紧截断 $\zeta$，在小球的更大邻域恒为一。分布恒等式

$$
 \zeta w=G_2*P(\zeta w)=G_2*B_\zeta w
$$

来自有一因子紧支撑时的卷积微分规则及 $P G_2=\delta_0$。在小球上源与观测分离，核对观测点实解析。具体地，正半径上的径向常微分方程系数解析，每个正半径紧区间存在共同的局部复化半径。源紧支撑且属于 $L^1$，可在缩小后的复邻域逐项积分。故 $w$ 内部实解析。

取实的径向截断 $\psi$，在障碍与选定大圆附近为一，在其外过渡到零。$\psi w$ 是合法的紧支撑零迹测试函数，因其在障碍附近与零边界能量函数相同，其他部分可在外域内部逼近。取弱等式虚部，得到

$$
 \int \psi'(r)J(r)\,dr=0,\qquad
 J(r)=\Im\int_{|x|=r}\bar w\,\partial_r w\,ds .
$$

把过渡压到任一足够大的半径，连续性给出 $J(r)=0$。因此

$$
 \int_{|x|=r}|w|^2\,ds
 =-\Im\int_{|x|=r}\bar w\,(\partial_r w-iw)\,ds=o(1).
$$

对任意固定整数 $m$，令 $a_m$ 为角向 Fourier 系数，$v=\sqrt r\,a_m$。Cauchy–Schwarz 给出 $v\to0$，出射条件给出 $v'-iv\to0$，故 $v'\to0$。逐模方程给出

$$
 v''+v=(m^2-1/4)r^{-2}v,\qquad
 |E'|\le |m^2-1/4|r^{-2}E,\quad E=|v|^2+|v'|^2.
$$

对固定 $r$ 及任意 $s>r$ 积分得 $E(r)\le e^{|m^2-1/4|/r}E(s)$，令 $s\to\infty$ 得 $E(r)=0$。圆上 Fourier 完备性及连续性给出外部开集上 $w=0$。实解析性和连通性给出整个外域 $w=0$。第三环上 $u=w$，所以 $f=0$，再由外领圈修正公式得 $u=0$。此处不使用带障碍的内部非共振假设。

### 有限半径下第二环的局部正则性

在含第二环的稍大开环上，形变固定，右端为零，$Q_{\rm cut}=Q_R$。令 $\rho=R+y$，$m=(N-2)/2$。对变换场 $W$，局部物理提升为 $U=(R/\rho)^m W$。由于 $\rho$ 在该闭邻域有正下界，可按分布乘积法则计算

$$
 \left(-\partial_x^2-\partial_\rho^2-\frac{N-2}{\rho}\partial_\rho-1\right)U
 =(R/\rho)^m(P+Q_R)W .
$$

对任意物理测试函数，先在横向单位球面取平均，角向 Laplace 项的球面积分为零，再以体积因子 $\rho^{N-2}$ 对两变量积分。故上式右端为零时，物理提升在旋转后的开集满足常系数 Helmholtz 弱方程。沿用上面截断卷积的论证，得到内部实解析性。第二环的物理交换子于是光滑紧支撑；在旋转轴附近可恒为零。由 [true_free_inverse](../lean/InverseTest.lean) 的源条件，真实回传在全空间为经典场，并在第一环邻域实解析。

在第一环，把回传乘以 $1-\alpha$ 后加回辅助场，弱交换子恰好抵消。在第二环，用 $1-\chi$ 乘辅助场后加回真实回传，第二环源抵消。其余区域只剩齐次方程或真实自由场。因而完整散射场在各外部开集都是常系数 Helmholtz 弱解，内部实解析。无穷远处它与真实回传相同。第一环上的连续未知量在第一步只需等于回传的值，这正是 [measured_return](../lean/EnergyReturn.lean) 的源识别问题。

### 内壁仅有有限正则性时的边界值

在应用解析轨道论证之前，不能先验使用内壁实解析性。此时只需总场连续到边界并具有零值。[Cylinder](../lean/ClassicalColumn.lean) 要求二阶导数连续的位置是开柱。中心障碍已有一侧正则共形领圈，公共微盘有显式圆形领圈。假定这些领圈到闭边的映射及逆映射一阶有界，Jacobian 有正下界。这是几何构造需要独立核实的条件。

在任一领圈的局部平直坐标 $t>0$ 内，拉回后的变换总场 $v$ 满足 $-\Delta v=c v$，其中 $c$ 有界，$v$ 零迹。其零迹来自能量空间定义和入射提升。作 $v$ 的奇延拓及 $c$ 的偶延拓。用正侧测试函数 $\varphi(t,\theta)-\varphi(-t,\theta)$ 验证反射后的弱方程，该差在 $t=0$ 消失。这里可先对光滑零迹测试作边缘截断，因差为 $O(t)$，截断导数产生的项在 $L^2$ 中趋于零。由零边界逼近，奇延拓属于局部 $H^1$。

取跨边的紧截断 $\zeta$，则 $P(\zeta v)=\zeta(c-1)v+B_\zeta v$ 属于紧支撑 $L^2$。二维 $G_2$ 的对数奇性局部平方可积，故 $G_2*P(\zeta v)$ 在较小邻域连续。具体地，截断覆盖所有差向量的核，卷积的平移差由核的 $L^2$ 平移差乘源的 $L^2$ 范数控制。该卷积等于 $\zeta v$，所以奇延拓有连续代表，在边界恒为零。此推导避免在证明轨道解析性之前预先假定解析内壁。

以上给出一条消除正则性循环的书面路线。最终形式证明对内部使用[局部化与正则性](../lean/InteriorSolution.lean)，在壁面通过[领圈上的模态衰减](../lean/WallExtension.lean)恢复连续性。[物理实现](../lean/RimRealization.lean)核对源及几何。上述反射方法是另一种书面推导。

## 十六、固定域形变、临界读出及横截性

本节对照 [energy_critical](../lean/EnergyCritical.lean) 的具体参数，检查哪些量必须在同一邻域中定义。沿用正文 $s\ge6$、$T=2L$，对应 Lean 中 $j=s-1$。用 $b_*$ 表示人工圆半径，以免与第二个 Bessel 零点 $b$ 混淆。二维微盘装置的半径为 $R_0$，旋转半径为 $R$。

### 参考域变形无需对逆映射求形状导数

先在标准圆柱的平面像 $a\le r\le A$ 上，取

$$
 D_{g,\tau}(re^{i\theta})=e^{-i\tau}P_g(\log(r/a)+i\theta)-re^{i\theta}.
$$

在两个相邻环带上分别沿径向使用端点位移，再乘固定径向截断使其在内侧小圆和外侧大圆附近消失，外侧截断在公共微盘之前完成。相邻块在接缝处迹相同。逐模估计
$\sup_{0\le\sigma\le T}e^{m\sigma}\le(1+e^{2mT})^{1/2}$，
再对 $\sum_m(1+|m|)|g_m|\sup e^{m\sigma}$ 用 Cauchy–Schwarz，给出整个平面上的 $W^{1,\infty}$ 界。接缝处不产生奇异的一阶弱导数。映射 $(g,\tau)\mapsto D_{g,\tau}$ 实解析，原点处位移为零。缩小邻域使位移 Lipschitz 常数小于 $1/2$。于是 $H_{g,\tau}=I+D_{g,\tau}$ 双 Lipschitz 且满射，满射性可对每个目标点 $y$ 解压缩方程 $x=y-D_{g,\tau}(x)$。

取参考装置为二维最终解 $g_*$ 的装置。设 $\zeta$ 是参考端点领圈上恒为一的截断，支撑避开障碍、所有过渡环及中间圆。取

$$
 F_{g,\tau,h}=H_{g,\tau}\circ H_{g_*,0}^{-1}+\zeta h .
$$

右侧逆映射固定，复合对位移为有界线性算子。基点 $F=I$，小邻域中保持上述双 Lipschitz 性。实参数 $h$ 只改变坐标。拉回的弱导数只需几乎处处定义，这里不要求人工端曲线有额外解析宽度。

写 $t=1/R$，$m=(N-2)/2$，$q_t(y)=m(m-1)t^2/(1+ty)^2$。在固定球上，$|t|\|F_2\|_\infty<1/2$ 后，$q_t(F_2)$ 和 $(1+tF_2)^m$ 的幂级数在 $W^{1,\infty}$ 中局部收敛。将截断势的截断函数取为整个运动支撑附近恒一，其复合因此固定。入射提升 $\ell$ 的截断同样选在固定区过渡。其拉回为负的固定截断乘 $(1+tF_2)^m e^{iF_1}$。

令 $J=\det DF$，$M=J(DF)^{-1}(DF)^{-T}$。在基点邻域，$J$ 正且一致远离零，$M$ 由矩阵逆的 Neumann 级数解析地依赖参数。取实部的弱型为

$$
 a_p(u,v)=\Re\int_\Omega\bigl[
   (M\nabla u)\cdot\nabla\bar v
   +J(Q^c\circ F-1)u\bar v\bigr],\qquad
 b_p(v)=-a_p(\ell\circ F,v).
$$

第二式用同一积分式定义在较大的第一变量空间 $H^1$，因为非齐次提升一般不在 $H^1_0$。系数的 $L^\infty$ 范数和 Cauchy–Schwarz 控制算子范数。基点处 $M=I$、$J=1$、$Q^c=0$，故 $a_p$ 正是 [helm](../lean/EnergyMass.lean)。在全部环上形变恒等，领圈修正和环上交换子不随参数变化。这里需要参数的实解析性。将双线性型中的物理测试函数共轭，不会对参数取复共轭。

### 端点与有限低模是固定的有界读取

在参考中心柱上把 $u$ 合成 $P_{g_*}$，再除以固定 $\lambda\ne0$。称所得函数为 $U$。有界 Jacobian 和逆 Jacobian 给出到柱上 $H^1$ 的有界映射。对光滑函数先选一条使 $L^2_\theta$ 范数不超过均方根的纬圈，沿径向积分再用 Cauchy–Schwarz，得到

$$
 \sup_{0\le x\le T}\|U(x,\cdot)\|_2
 \le T^{-1/2}\|U\|_{L^2}+\sqrt T\,\|\partial_xU\|_{L^2}.
$$

光滑逼近把读出延拓到 $C([0,T],L^2_\theta)$。端点取 Fourier 系数给出 $\ell^2$，有限低模乘各自的连续权重给出 [StripPacked](../lean/FPW/StripAlgebra.lean) 的有界线性输入。每个固定 $K$ 允许自己的常数。端点读出只要求 $L^2$，不能在此处偷换为全部高模的带权一致控制。

在真实参数上，由辅助问题和联立方程唯一性，改变 $h$ 后的物理场不变。端点附近 $u$ 等于变换后的总场，$\zeta=1$。对实 $h$ 求导时，可在这个固定领圈内先用光滑物理场验证恒等式，再与弱解的能量导数通过局部限制识别。由固定零阶迹与第十二节的切向递推，得到实际端点的 $H^s$ 输入。高频形状方向的控制来自联合解析性，未对任意 $H^s$ 输入的移位算子作算子范数微分。

### 横截性只需三项输入

记两列的第一角模之差为 $u$，沿柱的导数为 $v$，二阶导数为 $w$。令 $d=L/2$，$a=L$，$B=L+d$，并令

$$
 E=\|U_1-U_0\|_{\mathcal B_s}+
   \|C_1 U_1-C_0 U_0\|_{\mathcal B_{s-1}}.
$$

因为第一角模满足 $U_1''=U_1-(CU)_1$（此等式中的下标指角频率），$[a,B]$ 上有 $|u|,|w|\le E$。取 $z(x)=u(x)+(B-x)v(x)$，则 $z'=(B-x)w$，因此

$$
 d |v(a)|\le 2E+d^2E .
$$

这一步在[独立回归检查](../lean/Regression.lean)的 radial_gap 和 slope_gap 中使用同一柱方程和相同的带权坐标。带宽不减少，亦无需对能量函数直接读取法向导数。由整个柱解算子的解析性和带权乘积的连续性，系数、有限低模和端点三项输入收敛推出 $E\to0$。独立回归脚本中的 `slope_continuity` 和 `slope_nonzero` 分别证明斜率收敛和非零实部的保持。故只要已识别的平面列满足 $\Re U_1'(L)\ne0$，邻近列也满足同一非零条件。[PlanarSlope](../bridge/PlanarSlope.lean) 与 [SmallDevice](../bridge/SmallDevice.lean) 在实际二维有限阵列上建立平面基点的非零条件。

### 有限半径的内壁轨道

正整数 $m$ 的形状坐标在除去多项式权重后为 $(\overline{g_{-m}},e^{2mL}g_m)$，故平移 $\theta\mapsto\theta-\tau$ 给这一对同时乘 $e^{-im\tau}$。它保留实零模。对固定形状，逐项差的平方由该项范数平方的四倍控制。由一致收敛可知 $\tau\mapsto g^\tau$ 在形状范数连续。[独立回归检查](../lean/Regression.lean)的 orbit_cont、rotate_identity 及 wall_regular 处理了真实坐标中的强连续性、符号和解析隐函数推论。

在固定有限 $R$ 的精确零壁解处，辅助问题只改变中心坐标，使柱映射成为 $e^{-i\tau}P_g$。对 $g^\tau$ 有
$e^{-i\tau}P_{g^\tau}(\sigma+i\theta)=P_g(\sigma+i(\theta-\tau))$。
对每一条纬圈，其像集不变，内域由同一全局双 Lipschitz 变形给出，公共盘、势、入射及环上源方程都固定。实际装置相同，故把原物理解重新拉回即可得到转动参数下的解。这里需要联立系统在邻域内的唯一性。原解中间圆函数恒为零，重参数化后仍恒为零，因而投影方程沿轨道为零。仅仅知道未消除标量前的投影为零不足以推出这一点。

当联合解析性和导数可逆性得到验证时，[analytic_orbit](../lean/Rotating/Orbit.lean) 推出轨道解析。在任意固定角 $\theta_0$，把该轨道与取值于 $\theta_0$ 的连续线性泛函复合，再令 $\tau=\theta_0-\theta$，即得实际曲线对 $\theta$ 的解析性。此处无需再次损失带宽，也不必用指数权余量证明点值解析。正则性由 $|1+g+\partial_\xi g|>0$ 给出，其下界来自上面的闭柱一阶控制。实际零集和参考映射的对应见 [ArenaSpin](../bridge/ArenaSpin.lean) 和 [ArenaPhysical](../bridge/ArenaPhysical.lean)。

### 参数的选取顺序

先在二维固定入射的参考态选取可用的 Sobolev 阶数、反馈邻域和统一高模截断 $K$。再先取足够大的 $M$，后取足够大的有限 $N_{\rm disk}$，使最终解落在同一邻域。固定所有微盘、$\lambda$、$R_0$ 和外域截断半径。其后的邻域与常数可依赖整套装置及环境维数，最后才让旋转半径 $R$ 充分大。不能在 $R\to\infty$ 的同时改变盘组并沿用一个未经证明的一致逆界。
