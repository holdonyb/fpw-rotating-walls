# 从穿孔域弱方程到实际出射解族

四过渡环的书面证明，完成于 2026-12-22。对应 [turn_energy](../lean/TurnEnergy.lean)、[Matched](../bridge/PlanarMatch.lean) 和 [LocalProblem](../lean/LocalPair.lean)。这里采用四个过渡环和一个完整圆盘。[书面核验](unconditional-review.md)第 6 节采用外圆 DtN，[最终形式证明](energy-to-chart.md)采用三个过渡带。以下使用通常的 Sobolev 换元与迹定理、Rellich 紧嵌入、内部椭圆正则性、Fredholm 择一和 Banach 空间解析逆定理。

## 命题与输入

固定 $n\ge3$，$k=1,d=e_1$。取[二维有限装置](../bridge/PlanarField.lean)的一套公共微盘、平面最终形状 $g_*$ 和非零归一化常数 $\lambda$。使用二维输入的三个性质。

1. 中心柱 $P_g(\xi)=ae^\xi(1+g(\xi))$ 在 $0\le\Re\xi\le T=2L$ 上正则嵌入，内圈外的柱与微盘闭包分离，且形状在下述小邻域。$s\ge6$，形状范数平方为 $\sum_{j\in\mathbb Z}\langle j\rangle^{2s}(1+e^{2jT})|g_j|^2$，零模实，$g=\sum g_je^{j\xi}$。记 $P_{g,\tau}=e^{-i\tau}P_g$。
2. 同一阵列在 $g_*$ 的整个邻域上有实际平面出射解，入射 $e^{ix}$，除以固定 $\lambda$ 后在柱上等于反馈解。只需该场在开外域经典，连续至壁，总场在壁上为零。这里用[平面装置的邻域结论](../bridge/PlanarField.lean)，不能只用 $g_*$ 处的等式。
3. 该反馈的投影在 $g_*$ 为零，可微时其导数为同构，且归一化柱解第一模在 $L$ 的径向导数实部非零。见[反馈识别](../bridge/PlanarArray.lean)和[斜率](../bridge/PlanarSlope.lean)。下文的外问题构造本身只用前两项，最后取零点时才用第三项。

则对所有充分大的有限旋转半径 $R$，在同一个形状球上存在单位入射对应的真实高维出射散射场。其归一化中间圈投影 $\Phi_R$ 满足
$$
 \sup_g\big(\|\Phi_R-\Phi_\infty\|_{\mathcal Y}
    +\|D_g\Phi_R-D_g\Phi_\infty\|_{\mathcal X\to\mathcal Y}\big)
 \le C R^{-1/2},\qquad
 \|f\|_{\mathcal Y}^2=\sum_j\langle j\rangle^{2s}e^{2L|j|}|f_j|^2 .
$$
这里 $\mathcal X$ 是第一项中的形状空间，$\Phi_\infty$ 是第二项的实际反馈投影。结论只要求固定 $n$，常数可依赖整套已固定的二维装置。下文不令微盘数、阵列半径或 $\lambda$ 随 $R$ 变化。

## 1. 把实际方程写成固定域方程

令 $P=-\Delta-1$，$B_b=[P,b]=-(\Delta b)-2\nabla b\cdot\nabla$。按半径递增选取正距分离的闭环 $A_1,\ldots,A_4$，均在装置和变形支撑之外。光滑实截断 $c=1-\alpha,\chi,\gamma,\eta$ 依次在各环内由零升到一，各导数支撑紧含对应环。另取 $\beta$ 在第二环及其内侧的邻域为一，在第三环及其外侧的邻域为零。记
$$
 t=1/R,\quad \mu=(n-2)/2,\quad q_t=(1+ty)^\mu,\quad
 p_t=q_t e^{ix},\qquad Q_t=\mu(\mu-1)t^2/(1+ty)^2 .
$$
取 $b_*$ 大于第四环外半径且完整圆盘 $B_{b_*}$ 的 Dirichlet 谱不含 1。这可由单位盘离散谱按 $b_*^{-2}$ 缩放直接选取。只在盘内用 $|t|b_*<1/2$。在参考圆盘中挖去 $g_*$ 的中心闭障碍和公共闭微盘，得 $\Omega$，令 $E=H^1_0(\Omega;\mathbb C)$ 取实 Hilbert 结构。

直接在参考闭柱的像上规定
$$
 D_{g,\tau}(P_{g_*}(\xi))=P_{g,\tau}(\xi)-P_{g_*}(\xi).
$$
由 $\sup_\sigma e^{j\sigma}\le(1+e^{2jT})^{1/2}$ 和 Cauchy–Schwarz，形状范数控制闭柱上至二阶的导数，端圈有 $H^s$ 控制。固定的 $P_{g_*}$ 正则嵌入，故坐标逆有界至一阶。两条参考端圈是分离的 $C^2$ 简单闭曲线。在柱像外的两个窄法向领圈上，把对应端圈位移沿法线保持常值再光滑截成零，避开公共盘和四环。法向领圈由逆函数定理和紧性取得，延拓是固定的有界线性操作。接缝两侧位移相等，所以弱导数无界面测度。位移解析入 $W^{1,\infty}$，在 $(g_*,0)$ 为零。取
$$
 F=I+D_{g,\tau}+\zeta h,\qquad h\in\mathbb R^2 ,
$$
其中 $\zeta=1$ 于参考末端圈附近，支撑远离实际障碍、四环和中间圈。缩小邻域使全位移 Lipschitz 常数小于 $1/2$，由压缩映射求原像可知 $F$ 是全平面双 Lipschitz 同胚，在基点为恒等。变化 $h$ 不改变实际域。取截断 $\delta$ 在所有运动支撑、柱和障碍邻域为一，在第一环之前降到零。实际提升 $\ell=-\delta p_t$。注意其负号和它在整个柱上的取值。

设 $u\in E$，用 $u^\natural=u\circ F^{-1}$，$w=u^\natural+\ell$。定义
$$
 Z=G_2*(B_\gamma u^\natural),\qquad
 (T_Ku)(X)=\int_{A_2}K(X,Y)B_\chi u^\natural(Y)\,dY,\quad X\in A_1 ,
$$
其中 $G_m$ 为 $-\Delta_{\mathbb R^m}-1$ 的出射基本解，环上源延零。$K\in C(A_1\times A_2;\mathbb C)$ 独立取值。实际坐标中的系统为
$$
 (P+\beta Q_t)w=-B_\eta Z-B_c v,\qquad v=T_Ku . \tag{1}
$$
$v$ 仅连续时，$-B_cv$ 表示分布，对测试 $\varphi$ 的作用为 $\int_{A_1}v B_c\bar\varphi$。这是因为 $B_c$ 在紧支撑导数下形式反对称。取实部就是 [weakSource](../lean/WeakCut.lean)，三个系数取 $\Delta c,2c_x,2c_y$。用 $\varphi,i\varphi$ 恢复复等式。第四环同理。因各环上 $F=I,\ell=0$，这里的源正是零迹未知量的环上源。

换元后主型为
$$
 a(u,\varphi)=\Re\int_\Omega
 \left[M\nabla u\cdot\nabla\bar\varphi+
 J\big(\beta Q_t(F)-1\big)u\bar\varphi\right],
 \qquad J=\det DF,\quad M=J (DF)^{-1}(DF)^{-T},
$$
右端提升为 $-a(\ell\circ F,\varphi)$，第一变量允许 $H^1$。对零迹函数，先用紧支撑光滑逼近，双 Lipschitz 换元控制 $H^1$ 范数，内部紧支撑的拉回可再磨光，故双向保持零迹。提升按链式法则逐项给出 [consistent](../lean/IncidentFamily.lean) 的值和两导数，固定 cut 取 $-\delta$ 及其梯度。坐标可通过向闭圆盘的径向投影延拓，矩阵位移导数盘外取零，所有积分仅用盘内值。$\beta\circ F=\beta,\delta\circ F=\delta$。矩阵逆的 Neumann 级数和 $1+tF_2$ 的幂级数给出型及提升的联合实解析性。

## 2. 完整圆盘恒等式和外域唯一性

先只要求 (1) 第一式成立，允许任意连续 $v$，并允许把 $\ell$ 换成零。第三环稍大邻域内 $Pu^\natural=0$。故 $u^\natural$ 在那里光滑，$B_\gamma u^\natural$ 是光滑紧支撑源。此处内部正则性也可直接验证。取局部截断 $\xi$，在较小球上 $\xi u^\natural=G_2*P(\xi u^\natural)=G_2*B_\xi u^\natural$，源与该球分离。于是 $Z$ 全平面光滑，$PZ=B_\gamma u^\natural$，并且出射。

把 $\gamma u^\natural$ 穿过障碍延零。乘积属于 $H^1_0(B_{b_*})$。在整个圆盘上
$$
 P(\gamma u^\natural)=B_\gamma u^\natural-B_\eta Z
                     =P((1-\eta)Z).
$$
第一等式用到 $\gamma=1$ 于第四环、$\gamma=0$ 于势、提升及第一环源附近。第二等式用到 $\eta=0$ 于第三环。两项均在外圆零迹，完整圆盘非共振给出
$$
                 \gamma u^\natural=(1-\eta)Z . \tag{2}
$$
特别地，第三环内侧 $Z=0$，第三、四环之间 $u^\natural=Z$。这一步无需穿孔域的内特征值条件。

取基点 $t=0,g=g_*,\tau=h=0$，零提升和 $v=0$。在盘中设 $W=u^\natural+\eta Z$，在盘外用 $Z$。由 (2) 两者在外领圈完全相同，故没有接缝分布。$PW=0$，$W$ 在障碍上为零迹，内部光滑，外部出射。取径向实截断 $\psi$，在障碍附近为一，在任一足够大的半径附近过渡到零。$\psi W$ 有紧支撑且障碍上零迹，可作弱测试。取虚部得
$$
 \int\psi'(r)\Im\int_{|X|=r}\overline W\,\partial_r W\,ds\,dr=0.
$$
压缩过渡区，连续性给出该圆上的通量为零。没有在内壁假设法向导数存在。

为说明唯一性，令 $E_r=\partial_r W-iW$。零通量给 $\|W\|_{L^2(S_r)}\le\|E_r\|_{L^2(S_r)}=o(1)$，这里 $S_r$ 用弧长。对固定角模 $j$ 令 $b=\sqrt r\, W_j$，得 $b,b'\to0$，$b''+b=(j^2-1/4)r^{-2}b$。对 $H=|b|^2+|b'|^2$ 有 $|H'|\le |j^2-1/4|r^{-2}H$。从无穷远反推 $H=0$。Fourier 完备性和内部解析延拓给出 $W=0$ 于整个外域。连通性来自有限个分离圆盘的外域经同胚映射，内部解析性也可用上述分离卷积。第三环上 $\eta=0$，故 $u^\natural=0$，再得 $Z=0$，最后 $u=0$。这给出了 [turn_energy](../lean/TurnEnergy.lean) 的 unique 前提。

## 3. 整个平面参数邻域的消去和解析可逆性

仍取 $t=0$，允许所有邻近 $(g,\tau,h)$ 和任意连续 $v$。对 (1) 第一式的任一解，令 $b=\chi-\gamma$。在 $\operatorname{supp} b$ 的邻域内 $Pu^\natural=0$，因为提升、第一环源、第四环修正都避开这里。函数 $bu^\natural$ 延零后为光滑紧支撑函数，故
$$
 G_2*(B_\chi u^\natural-B_\gamma u^\natural)
  =G_2*P(bu^\natural)=bu^\natural .
$$
第一环上右端为零，且 (2) 已给 $Z=0$。所以
$$
 T_{K_\infty}u=0,\qquad K_\infty(X,Y)=G_2(X-Y). \tag{3}
$$
这也适用于零提升。对任一在邻域满足 consistent 的提升族，其三项在该邻域几乎处处等于上述固定提升的三项，沿 $t=0$ 限制即可。因此 (3) 包括 planar 前提中的两个分支和对所有提升族的量词。有限 $R$ 时该区域可能有势，不能沿用 (3)。

令 $D u=-B_\eta Z$，$S v=-B_c v$，二者均按弱作用理解。$S:C(A_1)\to E^*$ 有界。$D:E\to E^*$ 紧，因为 $B_\gamma:E\to L^1(A_3)$ 有界，第三至第四环的连续核积分将有界集映入一致有界等度连续集，最后施加有界弱作用。基点 $a_0+2\operatorname{mass}$ 是能量 Riesz 同构，质量项紧。因此 $A_0=a_0-D$ 是指数零的 Fredholm 算子。第 2 节证明其单射，故有界可逆。

写 $A=a-D$。联立算子为
$$
 \mathcal M=\begin{pmatrix}A&-S\\-T_K&I\end{pmatrix}:
 E\times C(A_1)\longrightarrow E^*\times C(A_1).
$$
基点 (3) 给 $T_{K_\infty}A_0^{-1}S=0$，故对任意右端 $(f,j)$ 可先取 $v=j+T_{K_\infty}A_0^{-1}f$，再取 $u=A_0^{-1}(f+Sv)$。这证明了满射和单射。邻域内 $T_K$ 对 $K$ 有界线性，故整体逆由 Neumann 级数联合实解析。在右端 $(-a(\ell\circ F,\cdot),0)$ 得唯一解析族 $(u,v)$，参数为 $(g,\tau,h,t,K)$。取 $t=0,K=K_\infty$ 时 (3) 迫使 $v=0$，此时 $w+\eta Z$ 接到外侧 $Z$ 就是平面散射场。

### 与同一套平面反馈的识别

这里补查一个迹问题。若第二项输入只给了连续至壁的经典场，可以先证明该场的总场在每个壁领圈属于 $H^1$。内壁有单侧共形坐标 $P_g$，微盘有圆形共形坐标。坐标和逆的一阶导数有界，Jacobian 远离零。平直半圆盘内拉回的总场 $U$ 连续至直径且在直径上为零，$-\Delta U=f$，其中 $f$ 为有界系数乘 $U$。将 $f$ 奇延拓并乘对称紧截断，以二维 $-\Delta$ 的对数基本解卷积。所得奇函数 $N$ 局部 $C^1$，因为核和一阶导数局部可积，其截断的平移在 $L^1$ 连续。较小半盘内 $U-N$ 调和，连续至直径并为零，调和反射给出跨直径的光滑延拓。因此 $U$ 局部至壁为 $H^1$ 且零迹。有限覆盖即可。

本构造的弱总场已是局部至壁 $H^1$ 零迹。两场之差具有零迹、齐次方程及出射性，可按第 2 节取截断测试并逐模消去。于是 $\tau=h=0$ 时对每个邻近 $g$，本构造的平面总场在柱上除以 $\lambda$ 确实等于反馈柱解。这个论证不要求输入已知法向迹。

## 4. 有限半径的物理识别

取 $R>2b_*$，$\rho=R+y$。$q_t=(\rho/R)^\mu$。对局部轴对称场有
$$
 (-\partial_x^2-\partial_\rho^2-(n-2)\rho^{-1}\partial_\rho-1)(q_t^{-1}w)
       =q_t^{-1}(P+Q_t)w .
$$
代入 $p_t$ 右侧也为零。第二环稍大邻域上 (1) 右端为零，故 $w$ 在这里光滑。其交换子 $f=B_\chi w$ 光滑且紧支撑于第二环。在 $\mathbb R\times\mathbb R^{n-1}$ 中令
$$
 \widetilde f(x,z')=q_t(x,|z'|-R)^{-1}f(x,|z'|-R),\quad
 Z_n=G_n*\widetilde f,\quad z(X)=q_t(X)Z_n(x,\rho e),
$$
其中 $e$ 是任意固定横向单位向量，源在旋转环外定义为零。源光滑、紧支撑且远离轴。旋转不变性给 $Z_n$ 轴对称，$(P+Q_t)z=f$ 在 $\rho>0$ 成立。对 $X\in A_1$ 沿横向球面积分，写 $D=|X-Y|,H=2\sqrt{\rho\rho'}$，令 $r=H\sin(\theta/2)$，则
$$
 z(X)=(T_{K_R}u)(X),\quad
 K_R=|S^{n-3}|\int_0^H r^{n-3}
 (1-r^2/H^2)^{(n-4)/2}G_n\big(\sqrt{D^2+r^2}\big)\,dr .
$$
确切地，$q_t(X)q_t(Y)^{-1}(\rho')^{n-2}=(\rho\rho')^\mu$，恰与角变量换元的分母抵消。第二环 $w=u^\natural$。取实际 $K=K_R$，由 (1) 得 $v=z|_{A_1}$，从而弱源 $-B_cv$ 等于光滑源 $-B_cz$。识别使用环上函数值，没有对一般连续 $v$ 求导。由[分离核估计](../lean/RingOperator.lean)，$\|K_R-K_\infty\|_\infty\le C/\sqrt R$，因为两环间距离有正下界和固定上界。因此所有充分大的 $R$ 均落入第 3 节的同一邻域。

在 $\rho>0$ 定义
$$
 s_R=(1-\chi)w+c z,\qquad U^{\rm sc}=q_t^{-1}s_R .
$$
首项在第二环外延零。利用 $\beta=1$ 于其支撑邻域、$c=1$ 于第二环、$\chi=0$ 于第一环，在外域逐项有
$$
 (P+Q_t)s_R=-(1-\chi)B_cz-B_\chi w+c f+B_cz=0 .
$$
第四环修正已被首项截断完全消去。系数平滑，故在开外域内部光滑。障碍附近 $s_R=w$，总场 $p_t+w$ 零迹。此时内壁由形状范数和 $s\ge6$ 已是 $C^2$ 图，局部零 Dirichlet 的 $H^2$ 正则性和二维嵌入给出连续到边界的代表，其值处处为零。也可在上述共形坐标中将零迹弱解奇延拓，有界系数偶延拓，用局部 $H^2$ 正则性。这一步不需要预先证明内壁解析。

取 [LocalProblem](../lean/LocalPair.lean) 中 $C=\alpha,\ B=1-\chi,\ U=q_t^{-1}w$，各函数将 $y$ 替换为 $\rho-R$。$U$ 只需在 $B$ 支撑及其邻域的外域取上述值，其余未用到的地方可任意定义。两截断旋转后光滑紧支撑，远离轴，且 $B$ 非局部常值处 $C=0$。$-\mathrm{cutSource}(B,U)$ 为 $\widetilde f$，因为 $-[P,1-\chi]=B_\chi$ 且共轭保留乘法截断。$B$ 支撑内的局部数据等式正是 $(P+Q_t)w=B_\alpha z$，若按 $\rho^\mu$ 共轭，两侧同乘 $R^\mu$。这里 $-B_c=B_\alpha$ 解释了该式的正号。

靠近整条轴和充分远处，$U^{\rm sc}=Z_n$，因而轴上光滑，无额外轴源。固定有限 $R$，令 $a_n=(n-1)/2$。在源紧集上 $|r\omega-Y|=r-\omega\cdot Y+O(r^{-1})$，径向导数为 $1+O(r^{-2})$，方向一致。出射基本解及其径向导数的渐近给
$$
 r^{a_n}e^{-ir}U^{\rm sc}(r\omega)=c_n\int e^{-i\omega\cdot Y}\widetilde f(Y)\,dY+O(r^{-1}),
 \qquad r^{a_n}(\partial_r-i)U^{\rm sc}(r\omega)=O(r^{-1}).
$$
这验证的是原空间的 Sommerfeld 条件和复远场。无需交换 $R\to\infty$ 与 $r\to\infty$。

## 5. 同一形状球上的临界估计

固定参考柱 $P_{g_*}$。其面积 Jacobian 为 $|P_{g_*}'|^2$，下界为正，速度有界。开柱至平面的推前面积受平面测度常数倍控制。把 $u$ 合成参考柱再除以 $\lambda$，是 $E\to H^1$ 有界映射。在 $h=0$ 时，因 $\ell=-p_t$ 于整个柱，该读数恰为
$$
 V=\lambda^{-1}(p_t+w)\circ P_{g,\tau},\qquad
 -(\partial_\sigma^2+\partial_\theta^2)V=C V,\quad
 C=|P'_g|^2(1-Q_t\circ P_{g,\tau}),\qquad V(0)=0.
$$
这对邻近的任意连续核 $K$ 均成立，因第一环源远离柱。内边界的连续代表如第 4 节所证。$H^1$ 有界读出 $C([0,T];L^2_\theta)$，可先在某一纬圈取不超过均方值的范数，再沿 $\sigma$ 积分径向导数。所以末端 $L^2$ 迹及任意有限组低模曲线联合解析。

改变 $h$ 时，把旧实际解用新映射拉回。实际域、全部截断、两个环上读数和实际提升都不变，因此仍解同一参数 $K$ 下的新方程。第 3 节的唯一性给实际 $w$ 不变。这里 $K$ 本来就作用在第二环上，不需要对整个能量空间的任意算子作此断言。对 $\Gamma(\theta)=P_{g,\tau}(T+i\theta)$，读出平移参数的各阶导数，得
$$
 Z_\nu=(\partial_X^\nu[\lambda^{-1}(p_t+w)])\circ\Gamma
 \quad (|\nu|\le s).
$$
这一步只在末端紧领圈上使用光滑实际解。固定其他参数，局部 Taylor 公式连同一阶空间导数在紧集上一致，故拉回后等式也在 $H^1$ 成立，取固定迹即可。每个 $Z_\nu$ 联合解析入 $L^2$。由
$\partial_\theta Z_\nu=\sum_i Z_{\nu+e_i}\Gamma'_i$
及 $\Gamma'\in H^{s-1}$，依次对 $j=1,\ldots,s$ 证明 $|\nu|+j\le s$ 时 $Z_\nu$ 解析入 $H^j$。所用乘法为 $H^{s-1}\times H^{j-1}\to H^{j-1}$，函数及弱导数给出闭图上的等价范数。故末端 $Z_0$ 解析入 $H^s$。

取 $d_0(\sigma)=\min(\sigma,T-\sigma)$，
$$
 \|b\|_{\mathcal B_j}^2=\sum_m\langle m\rangle^{2j}
 \sup_{[0,T]}e^{2|m|d_0}|b_m|^2 .
$$
当 $j>1/2$，逐模包络卷积与加权 $\ell^2$ 嵌入 $\ell^1$ 给出乘法有界。用 $\sigma+d_0\le T,\sigma-d_0\ge0$，得 $P_{g,\tau},P'_{g,\tau}$ 分别解析入 $\mathcal B_s,\mathcal B_{s-1}$。在小 $t$ 时按幂级数展开 $Q_t$，故 $C$ 解析入 $\mathcal B_{s-1}$。

令 $G_>$ 为 $|m|>M$ 上 $-\partial_\sigma^2+m^2$ 的双零端逆。核上界 $e^{-|m||\sigma-\sigma'|}/(2|m|)$ 和 $d_0$ 的 1-Lipschitz 性给 $G_>:\mathcal B_{s-1}\to\mathcal B_s$ 一致有界，且 $\mathcal B_s\to\mathcal B_s$ 范数至多 $T/(2(M+1))$。先在基点把 $C_*$ 截取有限角频，使余项在 $\mathcal B_{s-1}$ 足够小。有限频部分属于 $\mathcal B_s$，故再取大 $M$ 使 $\|G_>C_*\|_{s\to s}<1/2$。同时增大 $M$ 使 $\sum_m\sup e^{|m|d_0}|(C_*)_m|<(M+1)^2$。两条严格不等式在同一邻域保持，正是 [Admissible](../lean/FPW/StripInverse.lean) 所需的两种控制。此法允许先固定整套平面装置再取 $M$。

末端高模提升 $E_>$ 的乘子为 $\sinh(|m|\sigma)/\sinh(|m|T)\le e^{-|m|(T-\sigma)}$。记 $V_{\rm lo}$ 为低模，则
$$
 V=V_{\rm lo}+(I-G_>C)^{-1}(E_>Z_0+G_>C V_{\rm lo}).
$$
右侧解析入 $\mathcal B_s$。实际高模与该式的差在无权 $L^2$ 中受 $\|C\|_\infty/(M+1)^2<1$ 的收缩控制，故相等。各模连续给出每条纬圈上的等式。对应 [Chart](../lean/TurnColumn.lean) 时，场的定义只受闭柱上的条件约束。平面反馈若已定义在柱外，就在柱外沿用它的取值，从而函数相等也在全定义域成立。在中间圈 $d_0(L)=L$，乘 $e^{-i\theta}$ 仅作固定移频。令
$$
 \Psi(g,\tau,t,K)=\Pi(e^{-i\theta}V(L,\theta)/J_1'(b)),
$$
其中 $b$ 是 $J_1$ 的第二正零点，$\Pi$ 删去零模虚部。于是 $\Psi$ 联合解析入临界空间。由第 3 节，$\Psi(g,0,0,K_\infty)=\Phi_\infty(g)$。

由基点处连续性，取一个乘积球使 $D_{(t,K)}\Psi$ 与 $D_{(t,K)}D_g\Psi$ 在球上有界。这里没有使用无限维闭球紧性。沿 $(0,K_\infty)$ 到 $(1/R,K_R)$ 的线段积分，得到命题的 $C^1$ 估计，形状球独立于 $R$。指数宽度保持 $L$。同理得到整个 $V$ 在 $\mathcal B_s$ 的收敛。

## 6. 有限半径时的零壁、解析性与几何

输入 3 及第 5 节使解析隐函数定理适用。记局部唯一投影零点为 $g=G(\tau,t,K)$，取 $g_R=G(0,1/R,K_R)$。在固定有限 $R$ 有 $V(L,\theta)=i d J_1'(b)e^{i\theta}$，$d$ 实。由于实势和内端零迹，$\Im\int\bar V V_\sigma(L)\,d\theta=0$，故
$$
 dJ_1'(b)\Re\int e^{-i\theta}V_\sigma(L,\theta)\,d\theta=0.
$$
最后一个因子除以 $2\pi$ 即第一模斜率实部。其连续性可用 $\psi=(\sigma/L)e^{-i\theta}$ 将积分写成 $(0,L)\times\mathbb T$ 上 $\int(\nabla V\cdot\nabla\psi-CV\psi)$。第 3 节给出 $H^1$ 连续性，故由输入 3 对大 $R$ 非零。因此 $d=0$。真实高维总场在中间圈为 $\lambda q_t^{-1}V$，精确为零。

令 $g^\tau(\xi)=g(\xi-i\tau)$。逐模相位与控制收敛给出形状范数强连续性，并有
$$
 P_{g^\tau,\tau}(\sigma+i\theta)=P_g(\sigma+i(\theta-\tau)).
$$
故相应实际域相同。更换拉回坐标时，固定环上数据、公共盘、势及入射均不动。由联立逆唯一性，柱解只改变角参数。对 $g_R$，中间圈已全零，故 $g_R^\tau=G(\tau,1/R,K_R)$ 对充分小的 $\tau$ 成立。附近的轨道因此解析。对每个 $\theta_0$ 作连续线性求值 $g\mapsto g(i\theta_0)$，取 $\tau=\theta_0-\theta$，即得内壁实解析。没有对整个形状空间的平移群作算子范数微分。

最后说明盘坐标的接缝。第 1 节的分片双 Lipschitz 映射只用于弱式。对于[盘坐标要求](../lean/DiskProfile.lean)，内圈和中间圈可分别另选映射。写边界为 $r_0e^{i\theta}(1+g(\sigma_0+i\theta))$，$r_0=ae^{\sigma_0}$。由[基点条件](../bridge/PlanarLift.lean)中的 $\mathrm{traceBound}(s)\|g_*\|\le1/8$ 和[角向估计](../lean/WallImmersion.lean)，在邻域内 $|g|,|\partial_\theta g|<1/4$，其极角导数至少 $1-1/3>0$，绕数一，故为正的解析径向图 $r=r_*(\phi)$。映射 $re^{i\phi}\mapsto (r/r_*(\phi))e^{i\phi}$ 延拓原点为零，是全平面同胚，边界附近解析且导数可逆。这样避开了弱式坐标在接缝处可能缺少严格微分的问题。中间圈和内圈之间有非空开环，所有公共盘均在其外。有限个分离闭盘外部连通。旋转后，正半平面外部的路径可沿任意固定横向单位方向提升，负半平面绕行的部分可压到无障碍的近轴带。横向单位球面连通，轴点也可接入该带。由此得到外域连通。各旋转分量为 $B^2\times S^{n-2}$ 型，远离轴。把同一散射场限制到较大障碍的外部即可，两种障碍的复远场完全相同。

以上给出从指定二维输入到实际物理解族的书面推导。[Lean 主定理](../bridge/AllDimensions.lean)已由三个过渡带的方案证明。与这里四环方案的区别见[能量解说明](energy-to-chart.md)第 1 节，验收范围见[核验记录](verification.md)。
