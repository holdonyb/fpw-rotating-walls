# 单平面波与旋转双壁

**摘要**　旋转一个二维声软障碍会改变场方程和无穷远条件。我们在两条相隔正距的固定过渡环之间比较自由出射核，并通过一个附加源恢复真实的高维出射条件。在保持临界解析带宽的形状空间里，可以把有限的二维双壁装置延拓到每个固定的 $`n\ge3`$。障碍允许有公共分量，各分量具有 $`B^2\times S^{n-2}`$ 拓扑。

二维输入采用[二维双壁论文 §1–3](https://github.com/holdonyb/fpw-two-walls/blob/ecb4057/docs/paper.zh.md)。附录给出参数一致性和弱通量的细节。[Lean 主定理](../bridge/AllDimensions.lean)证明下述障碍类中的非唯一性。[形式化路线](energy-to-chart.md)采用辅助圆盘与三个过渡带，以真高维体势实现远处的出射场。本文使用外圆的出射边界算子。两条路线的结论与证明细节见[核验记录](verification.md)。

## 定理

设 $`n\ge3`$ 为任意固定整数，$`k>0`$，$`d\in S^{n-1}`$。

存在两组不同的有界开集

```math
D_-=B\sqcup H,\qquad D_+=B\sqcup O
```

满足：

- $`B`$ 为有限个非空有界域之并，且 $`\overline H\subset O`$。
- 每组内各连通分量的闭包两两正距分离。
- 所有分量的边界均为正则实解析超曲面。
- 每个分量均微分同胚于 $`B^2\times S^{n-2}`$。
- 两个外域 $`\mathbb R^n\setminus\overline{D_\pm}`$ 均连通。

对于同一单位入射平面波

```math
u^i(z)=e^{ikd\cdot z},
```

两组声软障碍的唯一出射总场满足

```math
U_-(z)=U_+(z)
\quad
(z\in\mathbb R^n\setminus\overline{D_+}).
```

特别地，对全部观测方向，

```math
\boxed{
u_-^\infty(\widehat z;d,k)
=
u_+^\infty(\widehat z;d,k)
\qquad\forall\widehat z\in S^{n-1}.
}
```

等式为复远场的精确等式。

先取 $`k=1,d=e_1`$。最后恢复尺度与方向。

---

## 一、二维输入及最终解处的非退化性

### 1.1 形状空间

沿用二维论文的记号，设

```math
a=j_{1,1},\qquad b=j_{1,2},\qquad
L=\log(b/a),\qquad T=2L,\qquad A=ae^T.
```

取整数 $`s\ge6`$。实 Banach 空间 $`\mathcal X`$ 由

```math
g(\xi)=\sum_{m\in\mathbb Z}g_m e^{m\xi},
\quad g_0\in\mathbb R,
```

及范数

```math
\|g\|_{\mathcal X}^2
=\sum_m\langle m\rangle^{2s}
(1+e^{2mT})|g_m|^2
```

定义。

以下用 $`\sigma`$ 表示柱上的实坐标，以免与物理平面波方向的坐标混淆。

令

```math
P_g(\sigma+i\theta)
=ae^{\sigma+i\theta}(1+g(\sigma+i\theta)).
```

当 $`g`$ 足够小时，这是 $`0\le\sigma\le T`$ 上的正则共形嵌入。由 $`\sigma=0,L`$ 两条曲线围成的平面域记为 $`H_g,O_g`$，满足

```math
\overline H_g\subset O_g\Subset B_{2A}.
```

输出空间为

```math
\mathcal Y=
\left\{f:
\sum_m\langle m\rangle^{2s}
 e^{2L|m|}|f_m|^2<\infty
\right\}.
```

设 $`\Pi`$ 只删去零模的虚部。

令

```math
\mathcal V=\{v\in L^2(B_{4A}):(\Delta+1)v=0\},
\qquad
v_0(X)=J_1(|X|)e^{i\arg X}.
```

给定背景 $`v\in\mathcal V`$，记 $`s_g[v]`$ 为内壁 Dirichlet 数据 $`-v`$ 对应的二维外部出射解，并定义

```math
\mathcal F(g,v)
=\frac{e^{-i\theta}}{J_1'(b)}
 (v+s_g[v])(P_g(L+i\theta)).
```

这里及以下的解析性均指实 Banach 空间解析性。

二维论文 §1 的输入为

```math
\mathcal F:\mathcal X\times\mathcal V\longrightarrow\mathcal Y
```

在 $`(0,v_0)`$ 邻域实解析，并且

```math
D_1(\Pi\mathcal F)(0,v_0):
\mathcal X\longrightarrow\Pi\mathcal Y
```

为有界实同构。

为明确这一输入的非退化来源，令

```math
C=\frac{aJ_1'(a)}{J_1'(b)},\qquad
r_j=\frac{H_j^{(1)}(b)}{H_j^{(1)}(a)}.
```

形状导数为

```math
\delta\mathcal F_m
=b\,l_m-Cr_{|1+m|}h_m,
```

其中

```math
h=\Re g(i\theta),\qquad l=\Re g(L+i\theta).
```

对 $`m>0`$，采用坐标 $`(h_m,e^{mL}l_m)`$，相应矩阵为

```math
\begin{pmatrix}
-Ce^{mL}r_{m+1}&b\\
-Ce^{mL}\overline{r_{m-1}}&b
\end{pmatrix}.
```

[Nicholson 积分](https://dlmf.nist.gov/10.9.E30)给出

```math
|r_{j+1}|<|r_j|.
```

具体地，将 $`|r_j|^2`$ 写成正测度下的期望，其中被积比

```math
\frac{K_0(2b\sinh t)}{K_0(2a\sinh t)}
```

严格递减，而由 $`j`$ 到 $`j+1`$ 的密度比严格递增。前一性质由

```math
q(x)=xK_1(x)/K_0(x),\qquad
q'(x)=(q(x)^2-x^2)/x>0
```

得到。

同时，[固定参数大阶渐近](https://dlmf.nist.gov/10.19.E2)给出

```math
e^{mL}r_{m\pm1}\longrightarrow e^{\mp L}.
```

因此各矩阵的逆一致有界。

零模导数是

```math
b(1-r_1^2)g_0,
```

其中 $`r_1=C/b`$ 为实数且 $`|r_1|<1`$。所以只需删去一个实标量，即零模虚部。

记

```math
S(g,v)=\Pi\mathcal F(g,v).
```

缩小邻域后，有实解析映射 $`\mathcal G`$ 满足

```math
S(\mathcal G(v),v)=0,
```

且该邻域内 $`D_1S`$ 均可逆。

二维论文所用的临界带宽估计在下文第五节重新证明，包括其在新势下的适用性。

### 1.2 固定完整的有限微盘装置

为区分两种半径，把二维微盘阵列半径记为 $`R_0`$，新旋转半径记为 $`R`$。

二维论文 §2 取

```math
R_0=N/5,\qquad
\theta_j=2\pi j/N,\qquad
Y_j=R_0(\cos\theta_j,\sin\theta_j),
```

```math
h_j=2+\cos(\theta_j-R_0\cos\theta_j),
```

```math
\varepsilon_j
=\exp\left(-\frac{\pi N}{2M\sqrt{R_0}h_j}\right).
```

公共盘组记为

```math
B_N=\bigsqcup_{j=0}^{N-1}B_{\varepsilon_j}(Y_j).
```

设 $`W_N[f]`$ 为以盘壁数据 $`-f`$ 求得的精确二维出射散射修正，$`K_N f`$ 为其在 $`B_{4A}`$ 的限制。

需要使用的微盘估计如下：

```math
\|K_N f\|_{\mathcal V}\le C_M
\max_j\|f\|_{C^1(\overline{B_{1/4}(Y_j)})},
\tag{1}
```

以及对 $`p(X)=e^{iX_1}`$，

```math
\left\|\frac{p+K_Np}{\lambda}-v_0\right\|_{\mathcal V}
\le C_A/M+C_{M,A}N^{-1/6},
\tag{2}
```

其中

```math
\gamma=\sqrt{2/\pi}e^{-i\pi/4},\qquad
\lambda=-\frac{M\gamma e^{iR_0}}2\ne0.
```

这两式来自二维论文的全角模微盘方程。简述其推导，以明确没有引入点散射近似。

用 $`H_0^{(1)}`$ 和源角均值写各盘单层。令 $`\mathsf P`$ 为每盘的常模投影，边界算子分解为

```math
\mathsf S=\mathsf D+\mathbf A_N\mathsf P+\mathsf E.
```

异盘中心矩阵满足

```math
\|\mathbf A_N\|\le CN^{1/3},\qquad
\|\mathsf E\|\le CN\max_j\varepsilon_j .
```

第一个估计来自循环矩阵的 Fourier 对角化。前半圈距离

```math
d_l=2R_0\sin(\pi l/N)\asymp l.
```

将 $`l\le N^{2/3}`$ 直接求和，得 $`O(N^{1/3})`$。其余倍增段 $`P\le l<2P`$ 上，相位的二阶差模为 $`\asymp P/N^2`$。以 $`\sqrt P/N`$ 为阈值分离接近 $`2\pi\mathbb Z`$ 的前差，再求和分部，未加权和为 $`O(N/\sqrt P)`$。乘振幅 $`O(P^{-1/2})`$ 后，各段为 $`O(N/P)`$，累加得到所需估计。

由[小参数展开](https://dlmf.nist.gov/10.8.E2)，自作用的常模乘子为

```math
-iN/(M\sqrt{R_0}h_j)+O(1),
```

非常模的主乘子为 $`-i/(\pi|m|)`$。于是

```math
\|\mathsf D^{-1}\mathsf P\|=O_M(N^{-1/2}),\qquad
\|\mathsf D^{-1}(I-\mathsf P)\|=O(1)
```

分别适用于相应的 $`H^1`$ 到 $`L^2`$ 空间。预条件后的扰动为 $`O_M(N^{-1/6})+O(N\max\varepsilon_j)`$。

Neumann 求逆给出密度常模

```math
b_j=-\frac{iM\sqrt{R_0}}N h_j f(Y_j)
      +O_{\ell_N^2,M}(N^{-2/3}D_f)
```

和非常模 $`O_{\ell_N^2(L^2),M}(\sqrt N\max\varepsilon_j D_f)`$，其中 $`D_f`$ 是式 (1) 右侧的最大范数。这已经包含全部盘间相互作用。

在中心固定球内代入 Hankel 渐近，得到式 (1)，且

```math
K_Np=-iM\gamma e^{iR_0}\frac1N
\sum_j h_je^{iR_0\cos\theta_j}e^{-ie_j\cdot X}
+O_{M,A}(N^{-1/6}).
```

权重分解为

```math
2e^{iR_0\cos\theta}
+\tfrac12 e^{i\theta}
+\tfrac12 e^{-i\theta}e^{2iR_0\cos\theta}.
```

周期解析求积误差由移至 $`\Im\theta=\pm1`$ 控制为
$`O_A(e^{-N+2R_0\sinh1})`$。两个快速项积分为 $`O_A(R_0^{-1/2})`$，中间项由 [Jacobi–Anger 展开](https://dlmf.nist.gov/10.12)给出 $`-iv_0/2`$。这就得到式 (2) 及所示 $`\lambda`$ 的符号。

### 1.3 最终解处的完整反馈导数

定义

```math
T_gv=K_Ns_g[v],\qquad
v_{\rm free}=(p+K_Np)/\lambda .
```

二维论文 §1.1 的内壁 Green 表示及其形状导数给出

```math
\sup_g(\|T_g\|+\|D_gT_g\|)=O_M(R_0^{-1/2}).
```

这里内壁到各盘的距离趋于无穷，而内壁的弱法迹在 $`H^{-1/2}`$ 中一致有界。对远处 Hankel 核取固定阶源、观测导数，均保留 $`O(R_0^{-1/2})`$ 的界。因此式 (1) 同样适用于形状导数。

依次取充分大的 $`M`$、充分大的有限 $`N`$，使

```math
v(g)=(I-T_g)^{-1}v_{\rm free},
\qquad
\|D(\mathcal G\circ v)\|<1/2
```

在所选形状球成立。得到最终不动点

```math
g_*=\mathcal G(v_*),\qquad v_*=v(g_*).
```

现在考虑真正需要延拓的二维投影方程

```math
\Phi_\infty(g)=S(g,v(g)).
```

对

```math
S(\mathcal G(v),v)=0
```

求导，在 $`v_*`$ 得

```math
D_2S=-D_1S\,D\mathcal G.
```

因此

```math
\boxed{
D\Phi_\infty(g_*)
 =
D_1S(g_*,v_*)
\big[I-D\mathcal G(v_*)Dv(g_*)\big].
}
\tag{3}
```

第一因子由 §1.1 的非退化性及邻域连续性可逆。第二因子由压缩估计可逆。故

```math
D\Phi_\infty(g_*):\mathcal X\to\Pi\mathcal Y
\quad\text{是有界实同构。}
```

这一步排除了最终微盘反馈重新产生零方向的可能性。

**从现在起，固定 $`M,N,R_0,\varepsilon_j,Y_j,\lambda`$ 的全部数值。** 它们均不再随新参数 $`R`$ 改变。

二维外部问题的全装置为

```math
\mathscr D_g=B_N\sqcup H_g.
```

令 $`w_{\infty,g}`$ 为它在单位平面波 $`p`$ 下的散射场。

由二维论文 §3 的精确反馈恒等式，在中心区域有

```math
\frac{p+w_{\infty,g}}{\lambda}
=v(g)+s_g[v(g)].
```

所以 $`\Phi_\infty`$ 正是整个二维物理装置的归一化外壁投影迹，无须再把微盘作为独立扰动处理。

---

## 二、旋转降维与真实自由出射核

### 2.1 共轭方程

写高维坐标为

```math
z=(x,z'),\qquad z'\in\mathbb R^{n-1},
\qquad \rho=|z'|,\qquad y=\rho-R.
```

子午坐标为 $`X=(x,y)`$。

置

```math
\mu=\frac{n-2}{2},\qquad
q_R(X)=\left(\frac{\rho}{R}\right)^\mu .
```

对于绕 $`x`$ 轴旋转不变的场 $`U`$，令

```math
V(X)=q_R(X)U(x,\rho).
```

直接计算得到

```math
q_R(-\Delta_n-1)U
=(P+Q_R)V,
```

其中

```math
P=-\partial_x^2-\partial_y^2-1,\qquad
Q_R=\frac{\mu(\mu-1)}{\rho^2}
=\frac{(n-2)(n-4)}{4(R+y)^2}.
\tag{4}
```

因此高维单位入射对应的子午入射为

```math
p_R(X)=q_R(X)e^{ix}.
```

在任意固定有界子午区域内，

```math
Q_R=O_{C^m}(R^{-2}),\qquad
p_R-p=O_{C^m}(R^{-1})
\tag{5}
```

对每个固定 $`m`$ 成立。

特别地，三维势为 $`-1/(4\rho^2)`$，四维势恒为零。

### 2.2 降维自由逆的精确核

记 $`G_n`$ 为 $`-\Delta_n-1`$ 的标准出射基本解，

```math
G_n(r)=\frac i4(2\pi r)^{-(n-2)/2}
 H^{(1)}_{(n-2)/2}(r).
```

对紧支撑于 $`\rho>0`$ 的子午源 $`f`$，将
$`q_R^{-1}f`$ 绕轴旋转为高维源，卷积 $`G_n`$，再乘 $`q_R`$。所得算子记为 $`\mathcal R_R`$。

它满足

```math
(P+Q_R)\mathcal R_Rf=f
```

于 $`\rho>0`$，并且解除了权重后的场是实际高维自由出射场。

若 $`X=(x,y)`$、$`Y=(x',y')`$，令

```math
D=|X-Y|,\qquad H=2\sqrt{\rho\rho'}.
```

高维距离为

```math
\sqrt{D^2+4\rho\rho'\sin^2(\varphi/2)}.
```

角积分中的体积元及共轭权重合为

```math
(\rho\rho')^{(n-2)/2}|S^{n-3}|
\sin^{n-3}\varphi\,d\varphi .
```

换元 $`t=H\sin(\varphi/2)`$，得到

```math
\boxed{
K_{n,R}(X,Y)=|S^{n-3}|\int_0^H
t^{n-3}
(1-t^2/H^2)^{(n-4)/2}
G_n(\sqrt{D^2+t^2})\,dt .
}
\tag{6}
```

这里的积分算子使用普通子午面积元 $`dY`$，没有额外的 $`\rho'`$ 权。

---

## 三、分离区域上的自由核收敛

这是高维构造所需的核心新估计。

**引理 1。** 设 $`E,F\subset\mathbb R^2`$ 为固定紧集且正距分离。对每个固定 $`n\ge3`$ 和非负整数 $`m`$，有

```math
\boxed{
\|K_{n,R}-G_2(|X-Y|)\|_{C^m(E\times F)}
\le C_{n,m,E,F}R^{-1/2}.
}
\tag{7}
```

#### 证明

先证函数值，再处理全部导数。

在稍大、仍然正距分离的区域上有

```math
0<\delta\le D\le C,\qquad H\asymp R.
```

为处理高维递推，定义多项式权版本

```math
I_n[p]=|S^{n-3}|\int_0^H
t^{n-3}(1-u)^{(n-4)/2}p(u)
G_n(\sqrt{D^2+t^2})\,dt,
\qquad u=t^2/H^2 .
```

原核即 $`I_n[1]`$。

### 3.1 三维基例

由 $`G_3(r)=e^{ir}/(4\pi r)`$，

```math
I_3[p]=\frac1{2\pi}\int_0^H
\frac{e^{i\sqrt{D^2+t^2}}}{\sqrt{D^2+t^2}}
\frac{p(t^2/H^2)}{\sqrt{1-t^2/H^2}}\,dt.
```

记

```math
s(t)=\sqrt{D^2+t^2},\qquad
w(t)=\frac{p(t^2/H^2)}{\sqrt{1-t^2/H^2}}.
```

利用

```math
\frac{e^{is}}s=\frac1{it}\frac d{dt}e^{is},
\tag{8}
```

可对振荡尾部直接估计。

在 $`0\le t\le H/2`$，

```math
|w(t)-p(0)|\le C_pt^2/H^2,\qquad
|w'(t)|\le C_pt/H^2 .
```

将 $`0\le t\le1`$ 绝对估计，其余用式 (8) 分部积分，得到

```math
\int_0^{H/2}\frac{e^{is}}s(w-p(0))\,dt
=O_p(H^{-1}).
```

在 $`H/2\le t\le H-1`$，有

```math
|w(t)|\le C_p\sqrt{\frac H{H-t}},\qquad
|w'(t)|\le C_p\frac{\sqrt H}{(H-t)^{3/2}}.
```

故

```math
\sup\left|\frac wt\right|
+\int_{H/2}^{H-1}\left|\left(\frac wt\right)'\right|dt
=O_p(H^{-1/2}).
```

再次使用式 (8)，这一段为 $`O_p(H^{-1/2})`$。

最后的端点区间满足

```math
\left|\int_{H-1}^H\frac{e^{is}}s w(t)\,dt\right|
\le CH^{-1/2}\int_0^1\tau^{-1/2}d\tau
=O_p(H^{-1/2}).
```

无权振荡尾 $`[H/2,\infty)`$ 由同一分部积分为 $`O(H^{-1})`$。

于是

```math
I_3[p]=\frac{p(0)}{2\pi}
\int_0^\infty\frac{e^{i\sqrt{D^2+t^2}}}
{\sqrt{D^2+t^2}}\,dt+O_p(H^{-1/2}).
```

令 $`t=D\sinh v`$，再由
[K 函数积分表示](https://dlmf.nist.gov/10.32.E9)和
[Hankel 连接公式](https://dlmf.nist.gov/10.27.E8)，按 Abel 极限，

```math
\int_0^\infty e^{iD\cosh v}\,dv
=K_0(-iD)=\frac{\pi i}{2}H_0^{(1)}(D).
```

这里 Abel 极限等于普通振荡积分，因为上面的尾部估计对附加阻尼 $`e^{-\epsilon s}`$ 也一致成立。

故

```math
I_3[p]=p(0)G_2(D)+O_p(H^{-1/2}).
\tag{9}
```

### 3.2 四维基例

出射基本解满足

```math
G_{n+2}(r)=-\frac1{2\pi r}G_n'(r).
\tag{10}
```

这由 [Hankel 导数递推](https://dlmf.nist.gov/10.6)及归一化常数直接得到。

因此

```math
I_4[p]=-\int_0^H p(t^2/H^2)
\frac d{dt}G_2(\sqrt{D^2+t^2})\,dt.
```

分部积分，

```math
\begin{aligned}
I_4[p]={}&p(0)G_2(D)
-p(1)G_2(\sqrt{D^2+H^2})\\
&+\int_0^H\frac{2t}{H^2}p'(t^2/H^2)
G_2(\sqrt{D^2+t^2})\,dt.
\end{aligned}
```

由[大参数 Hankel 渐近](https://dlmf.nist.gov/10.17.E5)，后两项均为 $`O_p(H^{-1/2})`$。

特别地，

```math
\boxed{K_{4,R}=G_2(D)-G_2(\sqrt{D^2+H^2}).}
\tag{11}
```

这也验证了式 (6) 的归一化。

### 3.3 任意高维

对 $`n\ge3`$，由式 (10)，

```math
I_{n+2}[p]=-\frac{|S^{n-1}|}{2\pi}
\int_0^H t^{n-2}(1-u)^{(n-2)/2}p(u)
\,d_tG_n(\sqrt{D^2+t^2}).
```

分部积分时两个端点都为零。

结合

```math
\frac{|S^{n-1}|}{2\pi}
=\frac{|S^{n-3}|}{n-2},
```

得到精确递推

```math
\boxed{
I_{n+2}[p]=I_n[\mathscr P_np],\qquad
\mathscr P_np=(1-2u)p+
\frac{2u(1-u)}{n-2}p'.
}
\tag{12}
```

注意

```math
(\mathscr P_np)(0)=p(0).
```

因此有限次递推后必降至三维或四维，且多项式权在零点的值保持为一。由式 (9) 及四维估计，

```math
K_{n,R}=G_2(D)+O_n(R^{-1/2})
```

在分离紧集上一致成立。

### 3.4 全部固定阶导数

这里可以避免在式 (6) 中直接微分移动端点。

核关于 $`X,Y`$ 对称，并在远离对角线处分别满足

```math
(P_X+Q_R(X))K_{n,R}=0,\qquad
(P_Y+Q_R(Y))K_{n,R}=0.
```

置 $`E_R=K_{n,R}-G_2(D)`$，则在四维乘积区域有

```math
\begin{aligned}
&(-\Delta_X-\Delta_Y-2+Q_R(X)+Q_R(Y))E_R\\
&\hspace{20mm}=-(Q_R(X)+Q_R(Y))G_2(D).
\end{aligned}
\tag{13}
```

右端任意固定阶导数是 $`O(R^{-2})`$，系数各阶一致有界。前面的函数值估计在稍大区域成立。连续应用内部椭圆估计和 Sobolev 嵌入，得到式 (7)。

引理得证。 $`\square`$

这个证明只要求两个子午区域正距分离，没有使用任何移动边界上的核估计。

---

## 四、双截断拼接与精确高维出射解

### 4.1 固定所有辅助区域

取一个固定大圆，包含所有 $`\mathscr D_g`$ 及其所需邻域。

在更外侧取两个固定同心过渡环 $`\mathcal A_1,\mathcal A_2`$，满足闭包正距分离，第一环在内。

选取光滑径向截断：

- $`\alpha=1`$ 在全部装置附近，在 $`\mathcal A_1`$ 内降至零。
- $`\chi=0`$ 在第一环及其邻域，在 $`\mathcal A_2`$ 内升至一。

从而

```math
\alpha\chi=0,\qquad
\chi=0 \text{ 于 }\operatorname{supp}d\alpha,\qquad
\alpha=0 \text{ 于 }\operatorname{supp}d\chi.
```

取更大的固定截断 $`\beta`$，在包含两个环及全部装置的区域恒为一，于更外面降至零。令

```math
Q_R^c=\beta Q_R .
```

对大 $`R`$，其支撑完全位于 $`y>-R`$，并可在整个平面上光滑定义为紧支撑势。

设

```math
\mathscr H=L^2(\mathcal A_1).
```

对给定 $`f\in\mathscr H`$，考虑二维辅助问题

```math
\begin{cases}
(P+Q_R^c)w=f&
\text{在 }\mathbb R^2\setminus\overline{\mathscr D_g},\\
w=-p_R&\text{在 }\partial\mathscr D_g,\\
w\text{ 满足二维出射条件}.
\end{cases}
\tag{14}
```

### 4.2 辅助问题的一致可解性及解析依赖

取包住 $`\operatorname{supp}\beta`$ 的固定外圆，用二维精确出射 DtN 截断无穷远。

在 $`g=g_*,R=\infty`$ 处，二维有界穿孔区域的弱形式加上足够大的 $`L^2`$ 项后强制。去掉该项为紧扰动。出射唯一性及唯一延拓排除核，因此 Fredholm 逆有界。

这个论证不要求中心内部或任何微盘内部的 Dirichlet 本征值避开波数一。

放置固定参考域到变动域的双 Lipschitz 映射 $`F_g`$，使其：

- 在中心柱上等于共形坐标 $`P_g`$ 所给的变形。
- 在公共盘、两过渡环及外圆附近恒为恒等。
- 对 $`g`$ 实解析依赖于 $`W^{1,\infty}`$。

可按二维论文 §1.1 将两端位移径向截断延伸实现。

拉回后主系数为

```math
(\det DF_g)DF_g^{-1}DF_g^{-T},
```

零阶项含

```math
(1-Q_R^c\circ F_g)\det DF_g.
```

由于 $`F_g`$ 只在 $`\beta=1`$ 的区域移动，势的复合对 $`g`$ 实解析。运动边界数据同样实解析。

由式 (5) 和算子 Neumann 级数，缩小 $`g_*`$ 的固定邻域后，式 (14) 唯一可解，可以写为

```math
w=w^0_{R,g}+L_{R,g}f,
\tag{15}
```

其中拉回后的算子满足

```math
\begin{aligned}
\|w^0_{R,g}-w^0_{\infty,g}\|_{H^1}&=O(R^{-1}),\\
\|L_{R,g}-L_{\infty,g}\|_{\mathscr H\to H^1}&=O(R^{-2}).
\end{aligned}
\tag{16}
```

这些估计对 $`g`$ 的一阶导数同样成立。

还可在略小的复化参数球上使用相同的 Neumann 级数，取得一致解析界。下文的参数导数估计均在这种较小邻域内理解。附录 A 证明加入局部平移、旋转后也可以统一选择这个邻域。

### 4.3 拼接残量的精确计算

写

```math
B=[P,\chi],\qquad C=[P,1-\alpha].
```

它们是分别支撑在第二环、第一环的一阶微分算子。

令

```math
z=\mathcal R_R Bw,
```

构造

```math
\boxed{
s_R=(1-\chi)w+(1-\alpha)z.
}
\tag{17}
```

在全部拼接区域 $`Q_R^c=Q_R`$。利用 $`f`$ 支撑于第一环及两个过渡环的分离，

```math
\begin{aligned}
(P+Q_R)((1-\chi)w)&=f-Bw,\\
(P+Q_R)((1-\alpha)z)&=Bw+Cz.
\end{aligned}
```

因此

```math
\boxed{
(P+Q_R)s_R=f+C\mathcal R_RBw.
}
\tag{18}
```

式 (17) 在障碍附近为 $`w`$，于是保留了全部所需的 Dirichlet 数据。

### 4.4 固定源空间上的小算子

记 $`\mathcal R_\infty=G_2*`$。

由于 $`\chi w`$ 在全部障碍附近为零，可将其补零成全平面的出射函数。由式 (14)，

```math
P(\chi w)=Bw-\chi Q_R^cw .
```

因此有精确恒等式

```math
\boxed{
\mathcal R_\infty Bw
=\chi w+\mathcal R_\infty(\chi Q_R^cw).
}
\tag{19}
```

截断势的修正项在右边的符号为正。

作用 $`C`$ 后，$`C(\chi w)=0`$，得到

```math
C\mathcal R_RBw
=C(\mathcal R_R-\mathcal R_\infty)Bw
+C\mathcal R_\infty(\chi Q_R^cw).
\tag{20}
```

第一项由引理 1 的分离核估计控制：

```math
\|C(\mathcal R_R-\mathcal R_\infty)Bw\|_{\mathscr H}
\le C R^{-1/2}\|w\|_{H^1(\mathcal A_2)}.
```

第二项中 $`\chi Q_R^c`$ 的支撑与第一环正距分离，而且其范数为 $`O(R^{-2})`$，故

```math
\|C\mathcal R_\infty(\chi Q_R^cw)\|_{\mathscr H}
\le CR^{-2}\|w\|_{H^1(\operatorname{supp}\beta)}.
```

结合式 (15)–(16)，令

```math
a_{R,g}=C\mathcal R_RBw^0_{R,g},\qquad
E_{R,g}=C\mathcal R_RBL_{R,g},
```

则

```math
\|a_{R,g}\|_{\mathscr H}
+\|E_{R,g}\|_{\mathscr H\to\mathscr H}
=O(R^{-1/2}).
\tag{21}
```

对 $`g`$ 的一阶导数也成立，因为 $`B,C`$ 所在区域的坐标固定。

取充分大的有限 $`R`$，解

```math
f_{R,g}=-(I+E_{R,g})^{-1}a_{R,g}.
\tag{22}
```

于是

```math
\|f_{R,g}\|_{\mathscr H}
+\|D_gf_{R,g}\|_{\mathcal X\to\mathscr H}
=O(R^{-1/2}).
\tag{23}
```

代回式 (18)，得到

```math
(P+Q_R)s_R=0
```

精确成立。

特别地，在全部装置附近，

```math
s_R=w^0_{R,g}+L_{R,g}f_{R,g},
```

故在固定参考域上有

```math
\boxed{
\|s_R-w_{\infty,g}\|_{C_g^1 H^1}
=O(R^{-1/2}).
}
\tag{24}
```

这里的 $`C_g^1`$ 表示在所选固定形状邻域内函数值及一阶形状导数的一致估计。

### 4.5 轴上的正则性和高维 Sommerfeld 条件

式 (17) 的第一项支撑在固定大子午球内。对足够大的 $`R`$，其旋转支撑与轴保持正距。

在轴附近以及装置外的充分远区域，

```math
q_R^{-1}s_R=q_R^{-1}\mathcal R_R Bw.
```

右端按定义恰为高维紧支撑源

```math
\widetilde f(x,z')
=q_R(x,|z'|-R)^{-1}(Bw)(x,|z'|-R)
```

与 $`G_n`$ 的卷积。

该源的支撑远离轴，并且对每个固定有限的 $`R`$ 都是紧集。因而卷积在轴附近光滑，旋转不变，并满足高维 Helmholtz 方程。共轭势在轴处的奇性没有被延伸到物理场中。

在无穷远，由基本解的出射渐近，

```math
r^{(n-1)/2}(\partial_r-i)(q_R^{-1}s_R)(r\omega)
\longrightarrow0
```

对 $`\omega\in S^{n-1}`$ 一致。

所以

```math
U_{R,g}=e^{ix}+q_R^{-1}s_R
\tag{25}
```

是旋转后 $`\mathscr D_g`$ 的真实高维外部声软总场。此处已经证明了出射性，无须假设二维外向条件在旋转后自动保持。

---

## 五、临界解析空间中的 $`C^1`$ 收敛

定义归一化柱上总场

```math
V_{R,g}(\sigma,\theta)
=\lambda^{-1}(p_R+s_R)(P_g(\sigma+i\theta)).
```

由共形变换及式 (4)，

```math
-\big(\partial_\sigma^2+\partial_\theta^2\big)V_{R,g}
=C_{R,g}V_{R,g},
\tag{26}
```

其中

```math
C_{R,g}=|P_g'|^2(1-Q_R(P_g)).
```

内端满足

```math
V_{R,g}(0,\theta)=0.
```

二维极限记为 $`V_{\infty,g}`$，对应系数

```math
C_{\infty,g}=|P_g'|^2 .
```

式 (24) 已给出

```math
V_{R,g}\longrightarrow V_{\infty,g}
\quad\text{于 }C_g^1H^1((0,T)\times\mathbb T).
\tag{27}
```

现在需要提升到恰好有指数权 $`e^{L|m|}`$ 的空间。

### 5.1 人工外端的完整 $`H^s`$ 迹

仅凭式 (27) 只能得到 $`H^{1/2}`$ 迹。这是需要补上的第一处。

选取人工端曲线 $`P_g(T+i\theta)`$ 的固定公共领圈。该领圈与所有实际边界、两个过渡环均正距分离。

取光滑截断 $`\eta`$，在该端曲线的参考领圈恒为一，支撑在稍大的公共领圈。

对小的二维常向量 $`h`$，把前面的参考映射替换成

```math
F_{g,h}=F_g+\eta h .
```

该映射不改变任何实际障碍或外圆，只改变参考参数化。

式 (14) 的拉回求逆论证对 $`(g,h)`$ 实解析，并具有一致的局部复化邻域。式 (20)–(23) 同样成立，因为两个环上的映射不变。

在人工端参考领圈上，这给出

```math
(g,h)\longmapsto
(p_R+s_R)(F_g(\cdot)+h)
```

取值于 $`H^1`$ 的实解析依赖，及与极限之差 $`O(R^{-1/2})`$ 的一致解析估计。

关于 $`h`$ 求任意固定阶导数，得到

```math
(\partial_X^\nu(p_R+s_R))\circ F_g
```

在领圈内的 $`H^1`$ 控制与收敛。取迹后，所有这些物理导数在端圈上均有 $`H^{1/2}`$ 控制，因而有 $`L^2`$ 控制。

记

```math
Z_\nu(\theta)
=(\partial_X^\nu(p_R+s_R))(P_g(T+i\theta)).
```

链式法则给

```math
\partial_\theta Z_\nu
=\sum_{j=1}^2
Z_{\nu+e_j}\,\partial_\theta(P_g)_j .
\tag{28}
```

因 $`\partial_\theta P_g(T+i\cdot)\in H^{s-1}`$，从所有所需 $`Z_\nu`$ 的 $`L^2`$ 控制出发，递推式 (28)，利用一维 Sobolev 乘法，可依次取得 $`H^1,\ldots,H^s`$。

同样递推差值及 $`g`$ 导数，得到

```math
\boxed{
Z_R(g):=V_{R,g}(T,\cdot),\qquad
\|Z_R-Z_\infty\|_{C_g^1H^s}=O(R^{-1/2}).
}
\tag{29}
```

该方法也给出 $`g\mapsto Z_R(g)`$ 的实解析性。整个论证没有对运动边界的奇异层势作微分。

### 5.2 临界柱空间

令

```math
d(\sigma)=\min(\sigma,T-\sigma),
```

并定义

```math
\|u\|_{\mathcal B_q}^2
=\sum_m\langle m\rangle^{2q}
\left(\sup_{0\le\sigma\le T}
e^{|m|d(\sigma)}|u_m(\sigma)|\right)^2.
```

当 $`q>1/2`$，这是 Banach 代数。理由是

```math
e^{|m|d}\le e^{|j|d}e^{|m-j|d}
```

将加权乘积控制为非负 Fourier 包络的卷积，再使用 $`\ell_q^2\hookrightarrow\ell^1`$ 和 Young 不等式。

由 $`g`$ 的单向指数模结构，

```math
P_g\in\mathcal B_s,\qquad P'_g\in\mathcal B_{s-1}.
```

写 $`Y_g=\Im P_g`$。在 $`\mathcal B_s`$ 中，用收敛幂级数展开

```math
Q_R(P_g)
=\frac{(n-2)(n-4)}{4R^2}
(1+Y_g/R)^{-2}.
```

当 $`R`$ 足够大，

```math
\|Q_R(P_g)\|_{C_g^1\mathcal B_s}=O(R^{-2}).
```

因此

```math
\boxed{
\|C_{R,g}-C_{\infty,g}\|_{C_g^1\mathcal B_{s-1}}
=O(R^{-2}).
}
\tag{30}
```

这个估计在原指数权上成立，没有缩短 $`L`$。

### 5.3 无端点损失的高模求解

取充分大的固定整数 $`K`$。令 $`V_<`$ 是 $`|m|\le K`$ 的低模投影。由式 (27) 和一维 $`H^1\hookrightarrow C`$，

```math
\|V_{R,<}-V_{\infty,<}\|_{C_g^1\mathcal B_s}
=O(R^{-1/2}).
\tag{31}
```

对 $`|m|>K`$，令 $`G_>`$ 为

```math
-\partial_\sigma^2+m^2
```

的双端零 Dirichlet 逆，低模置零。其正核不超过

```math
\frac{e^{-|m||\sigma-\tau|}}{2|m|}.
```

由 $`d`$ 的 Lipschitz 常数为一，

```math
e^{|m|(d(\sigma)-d(\tau))}
e^{-|m||\sigma-\tau|}\le1.
```

故

```math
G_>:\mathcal B_{s-1}\to\mathcal B_s
```

有界。

令 $`C_0=a^2e^{2\sigma}`$。由于它没有角依赖，

```math
\|G_>C_0\|_{\mathcal B_s\to\mathcal B_s}
\le \frac{T\sup C_0}{2(K+1)}.
```

先取 $`K`$ 足够大，再取初始二维形状球足够小，并取 $`R`$ 足够大，可使

```math
\|G_>C_{R,g}\|_{\mathcal B_s\to\mathcal B_s}<1/2.
\tag{32}
```

这里使用二维论文初始形状球的小性，最终的 $`g_*`$ 已在其中。

外端高模的谐提升 $`E_>Z`$ 的乘子为

```math
\frac{\sinh(|m|\sigma)}{\sinh(|m|T)}
\le e^{-|m|(T-\sigma)},
```

故

```math
E_>:H^s\to\mathcal B_s
```

有界。

高模方程为

```math
W_R=E_>Z_R+G_>\{C_{R,g}(V_{R,<}+W_R)\}.
\tag{33}
```

由式 (32) 唯一可解。真实高模在无权 $`L^2`$ 中也满足这一方程。两者之差的无权算子范数不超过

```math
\|C_{R,g}\|_\infty/(K+1)^2<1.
```

故二者相等，并由逐模连续性在全部纬圈相等。

结合式 (29)–(33) 及逆算子求导，得到

```math
\boxed{
\|V_{R,g}-V_{\infty,g}\|_{C_g^1\mathcal B_s}
=O(R^{-1/2}).
}
\tag{34}
```

同一论证给出两个映射在形状变量上的实解析性。

因为 $`d(L)=L`$，评价 $`\sigma=L`$ 是
$`\mathcal B_s\to\mathcal Y`$ 的有界算子。固定移频 $`e^{-i\theta}`$ 在 $`\mathcal Y`$ 上有界。因此定义

```math
\mathcal F_R(g)=\frac{e^{-i\theta}}{J_1'(b)}
 V_{R,g}(L,\theta),
\qquad
\Phi_R=\Pi\mathcal F_R,
```

便得到所需结论

```math
\boxed{
\|\Phi_R-\Phi_\infty\|_{C^1(\mathcal U;\Pi\mathcal Y)}
=O(R^{-1/2})
}
\tag{35}
```

其中 $`\mathcal U`$ 是 $`g_*`$ 的一个固定有界开邻域。

这个结论保持了二维线性逆所需要的完整临界带宽。

---

## 六、有限旋转半径下的精确双壁

设

```math
D_*=D\Phi_\infty(g_*).
```

由式 (3)，它可逆。

取 $`g_*`$ 附近足够小的闭球。由连续性和式 (35)，对充分大的有限 $`R`$，

```math
g\longmapsto g-D_*^{-1}\Phi_R(g)
```

在该球内为压缩自映射。

因此存在唯一邻近解 $`g_R`$，满足

```math
\Phi_R(g_R)=0,\qquad
\|g_R-g_*\|_{\mathcal X}=O(R^{-1/2}).
\tag{36}
```

而且

```math
D\Phi_R(g_R):\mathcal X\to\Pi\mathcal Y
```

仍可逆。

目前仅剩一个实标量。写

```math
\mathcal F_R(g_R)=ic_R,\qquad c_R\in\mathbb R,
```

即

```math
V_{R,g_R}(L,\theta)
=ic_RJ_1'(b)e^{i\theta}.
```

在 $`0<\sigma<L`$ 上，方程 (26) 的系数为实数，内端迹为零。Green 恒等式的虚部给出

```math
0=\Im\int_0^{2\pi}
\overline{V_{R,g_R}(L,\theta)}
\partial_\sigma V_{R,g_R}(L,\theta)\,d\theta.
```

代入剩余模得到

```math
0=-c_RJ_1'(b)\Re\int_0^{2\pi}
 e^{-i\theta}\partial_\sigma V_{R,g_R}(L,\theta)\,d\theta.
\tag{37}
```

在基态 $`g=0,v=v_0`$，最后的实部为

```math
2\pi bJ_1'(b)\ne0.
```

二维选择的邻域保证它在最终二维解处仍非零。

由式 (24)、局部内部正则性和式 (36)，在 $`L`$ 附近的固定内领圈，物理梯度迹连续收敛。也可以直接使用 §5.1 的平移参数论证取得该结论。因此式 (37) 的最后一个因子在充分大 $`R`$ 下仍非零。

于是

```math
\boxed{c_R=0.}
```

故在有限 $`R`$ 下，

```math
V_{R,g_R}(0,\theta)
=V_{R,g_R}(L,\theta)=0.
\tag{38}
```

这两条都是严格零壁。没有使用从近似零远场推断精确零远场的步骤。

---

## 七、内壁的实解析性

外壁位于全纯柱的内部纬圈 $`\sigma=L`$，其正则实解析性已经成立。

内壁目前仅从 $`\mathcal X`$ 得到 $`H^s`$ 正则性。需要另外证明指数余量。

这里可用局部旋转坐标完成，避免改变真实高维装置。

固定刚才得到的有限 $`R`$。取小实数 $`\tau`$，将中心柱上的参考映射替换为

```math
P_{g,\tau}(\xi)=e^{-i\tau}P_g(\xi).
\tag{39}
```

在中心区域外光滑截断旋转位移，使映射在全部公共盘、两个过渡环及外圆附近恒为恒等。

例如在中心参考环内使用式 (39)，再把端点位移沿半径截断延伸。对小 $`g,\tau`$，它是双 Lipschitz 变形，并对 $`(g,\tau)`$ 实解析。

此次辅助物理问题的中心障碍是

```math
e^{-i\tau}H_g,
```

公共盘、入射、旋转轴及高维自由逆保持固定。中心处的共形柱系数变成

```math
|P'_g|^2\{1-Q_R(e^{-i\tau}P_g)\}.
```

该系数对 $`(g,\tau)`$ 实解析地取值于 $`\mathcal B_{s-1}`$。

第四、五节的求逆、平移参数及高模论证因此同样适用，给出一个实解析的投影映射

```math
\Psi_R(g,\tau):\mathcal X\times\mathbb R\to\Pi\mathcal Y.
```

在 $`\tau=0`$ 时，

```math
\Psi_R(g,0)=\Phi_R(g).
```

由 $`D\Phi_R(g_R)`$ 可逆，实解析隐函数定理给出唯一邻近的实解析曲线

```math
\tau\longmapsto \widehat g(\tau),
\qquad
\widehat g(0)=g_R,\qquad
\Psi_R(\widehat g(\tau),\tau)=0.
\tag{40}
```

另一方面，定义

```math
g_R^\tau(\xi)=g_R(\xi-i\tau).
```

它保留约束 $`g_0\in\mathbb R`$，并在 $`\mathcal X`$ 中保持范数，且随 $`\tau`$ 连续。

直接计算，

```math
e^{-i\tau}P_{g_R^\tau}(\xi)=P_{g_R}(\xi-i\tau).
\tag{41}
```

所以该参数下的实际中心内壁、实际中心外壁和原来完全相同，仅参数化发生平移。公共盘及物理入射也完全相同。

由式 (38)，

```math
\Psi_R(g_R^\tau,\tau)=0.
```

局部唯一性推出

```math
\widehat g(\tau)=g_R^\tau.
```

于是

```math
\tau\mapsto g_R(\,\cdot-i\tau)
```

在 $`\mathcal X`$ 中实解析。存在 $`r>0,C<\infty`$，使

```math
\|(|m|^j(g_R)_m)_m\|_{\mathcal X}
\le Cj!r^{-j}.
```

对任意 $`0<\epsilon<r`$，把上式乘 $`\epsilon^j/j!`$ 后求和，得到

```math
\boxed{
\|(e^{\epsilon|m|}(g_R)_m)_m\|_{\mathcal X}<\infty .
}
\tag{42}
```

所以 $`g_R`$ 全纯延拓至包含内端的更大条带，$`P_{g_R}(i\theta)`$ 为实解析曲线。

正则性由形状球内的一致 $`C^1`$ 小扰动保证。

至此，两条中心壁和全部公共盘壁都是正则实解析曲线。

---

## 八、旋转为实际高维障碍

对任意闭包位于 $`y>-R`$ 的子午域 $`E`$，定义

```math
\operatorname{Rot}_R(E)
=\{(x,(R+y)\omega):(x,y)\in E,\quad
\omega\in S^{n-2}\}.
```

取

```math
B=\operatorname{Rot}_R(B_N),\qquad
H=\operatorname{Rot}_R(H_{g_R}),\qquad
O=\operatorname{Rot}_R(O_{g_R}).
```

### 8.1 几何与拓扑

因为所有子午域均位于固定有界集，大 $`R`$ 时

```math
R+y>R/2>0.
```

映射

```math
E\times S^{n-2}\to\operatorname{Rot}_R(E),\qquad
((x,y),\omega)\mapsto(x,(R+y)\omega)
```

是微分同胚，逆映射为

```math
(x,z')\mapsto
\left((x,|z'|-R),\frac{z'}{|z'|}\right).
```

每个子午域均为光滑 Jordan 域，故每个旋转分量微分同胚于

```math
B^2\times S^{n-2}.
```

解析性由 $`|z'|>0`$ 上实解析的径向坐标以及子午解析壁直接得到。其边界为

```math
S^1\times S^{n-2}
```

型正则实解析超曲面。

对两点有

```math
\begin{aligned}
&|(x,\rho\omega)-(\widetilde x,\widetilde\rho\widetilde\omega)|^2\\
&=(x-\widetilde x)^2+(\rho-\widetilde\rho)^2
+\rho\widetilde\rho|\omega-\widetilde\omega|^2\\
&\ge |(x,y)-(\widetilde x,\widetilde y)|^2 .
\end{aligned}
```

故子午面各闭包的正距分离原样保留。

嵌套关系也保留：

```math
\overline H\subset O,\qquad H\ne O.
```

### 8.2 外部连通

在开半平面

```math
\mathbb H_R=\{(x,y):y>-R\}
```

中删去任一组子午闭障碍。

由于只有有限个正距分离、远离半平面边界的闭 Jordan 域，其补集道路连通。连接两点的折线路径可以在各自互离的外领圈中绕开相应障碍。

去掉轴的高维外域与

```math
\left(\mathbb H_R\setminus\overline{\mathscr D}\right)
\times S^{n-2}
```

微分同胚。

由于 $`n\ge3`$，$`S^{n-2}`$ 连通，因此这部分道路连通。轴附近没有障碍，轴上的点都可由短线段接入该连通区域。完整外域遂道路连通。

### 8.3 两组障碍的总场

令

```math
D_-=B\sqcup H,\qquad D_+=B\sqcup O .
```

第四节构造的 $`U_{R,g_R}`$ 在第一组障碍外满足真实高维 Helmholtz 方程、真实 Sommerfeld 条件和单位平面波入射。

在全部公共盘旋转壁以及内壁上，Dirichlet 条件来自式 (14)、(17)。

在外壁上，式 (38) 给出

```math
q_RU_{R,g_R}=0.
```

由于此处 $`q_R>0`$，故

```math
U_{R,g_R}|_{\partial O}=0.
```

因此第一组的总场限制于

```math
\mathbb R^n\setminus\overline{D_+}
```

后即为第二组的总场。

由声软外部出射唯一性，

```math
U_-=U_+\quad\text{于共同外域}.
```

两散射场在充分远区域逐点相等，故全部方向的复远场精确相等。

---

## 九、恢复任意波数与方向

取 $`Q\in SO(n)`$ 使 $`Qe_1=d`$。

对归一化构造的障碍 $`D_\pm`$，定义

```math
D_\pm^{k,d}=k^{-1}QD_\pm .
```

对应总场为

```math
U_\pm^{k,d}(z)=U_\pm(kQ^Tz).
```

则

```math
(\Delta+k^2)U_\pm^{k,d}=0,
\qquad
u^i(z)=e^{ikd\cdot z}.
```

若 $`s`$ 为归一化散射场，设 $`r'=kr`$，则

```math
r^{(n-1)/2}(\partial_r-ik)s(kQ^Tz)
=k^{1-(n-1)/2}
(r')^{(n-1)/2}(\partial_{r'}-i)s(kQ^Tz).
```

所以 Sommerfeld 条件保留。

两场在共同外域的逐点等式同样保留，因而任意给定 $`k,d`$ 的结论成立。 $`\square`$

---

## 十、证明依赖、适用范围和剩余问题

### 10.1 各关键环节的核查结果

| 环节 | 结果 | 证明位置 |
|---|---|---|
| 二维最终反馈解的投影线性化 | 有界实同构 | 式 (3) |
| 微盘数、半径、归一化常数 | 可先固定为有限装置 | §1.2–1.3 |
| 三维自由核尾积分 | $`O(R^{-1/2})`$ | 式 (9) |
| 四维自由核 | 精确镜像差公式 | 式 (11) |
| 任意固定高维 | 多项式权分部积分递推 | 式 (12) |
| 分离核任意固定阶导数 | $`O(R^{-1/2})`$ | 式 (13) |
| 拼接残量 | 符号及支撑关系成立 | 式 (18) |
| 截断势余项 | $`O(R^{-2})`$ | 式 (19)–(20) |
| 真实高维出射及轴正则 | 高维紧源卷积保证 | §4.5 |
| 人工外端 $`H^s`$ 迹 | 局部平移参数与链式递推 | 式 (29) |
| 临界解析带宽 | 保持 $`e^{L|m|}`$ | 式 (34)–(35) |
| 有限 $`R`$ 精确零壁 | 投影求逆及实势通量 | 式 (36)–(38) |
| 内壁实解析性 | 局部旋转与唯一性 | 式 (39)–(42) |
| 高维外部连通与缩放 | 成立 | §8–9 |

所用基础结果包括标准的出射 Dirichlet 唯一性、Fredholm 理论、内部椭圆正则性、Sobolev 迹与乘法、Banach 空间解析隐函数定理，以及文中列出的特殊函数恒等式。

### 10.2 不能由此推出的窄版本

**每个分量同胚于 $`n`$ 维球。** 本构造的每个分量均形变收缩到 $`S^{n-2}`$，所以

```math
H_{n-2}(B^2\times S^{n-2};\mathbb Z)\cong\mathbb Z .
```

而 $`n`$ 维球可缩。这两个拓扑类型明确不同。三维情况下得到的是实心环面。

**每组障碍只有一个连通分量。** 本构造保留了 $`N`$ 个公共被动分量和一个中心分量，共 $`N+1`$ 个。现有证明没有提供去掉公共分量或把它们连接起来并同时保留精确双零壁的方法。

**禁止公共分量。** 两组障碍使用完全相同的有限微盘旋转装置，这一限制也超出了本构造。

## 附录 A　联立求逆与参数导数

### A.1 联合未知量与固定空间

取固定外圆，内部参考穿孔区域记为 $`\Omega`$。定义

```math
\mathscr E=H^1(\Omega),\qquad
\mathscr H=L^2(\mathcal A_1).
```

令 $`\mathscr E_0`$ 为实际障碍参考边界上零迹的子空间，设

```math
\mathscr Z=
\mathscr E_0^*
\times H^{1/2}(\partial_{\rm obs}\Omega).
```

把形状变量、辅助旋转和局部平移统一写为

```math
a=(g,\tau,h).
```

基点取

```math
a_*=(g_*,0,0).
```

采用第 4 节的双 Lipschitz 拉回，令

```math
A_R(a):\mathscr E\longrightarrow\mathscr Z
```

表示包含外圆出射 DtN 和实际障碍 Dirichlet 迹的辅助算子。

令

```math
J:\mathscr H\to\mathscr Z
```

为第一环源的自然注入，边界分量为零。

因为所有参数变形都在两个过渡环附近恒为恒等，算子

```math
K_R=C\mathcal R_RB:\mathscr E\to\mathscr H
```

与 $`a`$ 无关。

所需的全部方程可以合成

```math
\boxed{
\begin{pmatrix}
A_R(a)&-J\\
K_R&I
\end{pmatrix}
\binom{w}{f}
=\binom{b_R(a)}0.
}
\tag{43}
```

其中 $`b_R(a)`$ 是变换后负入射的 Dirichlet 数据。

### A.2 二维极限的 Schur 补恰好为恒等

记

```math
A_*=A_\infty(a_*).
```

二维出射唯一性和 Fredholm 理论给出 $`A_*^{-1}`$ 有界。

对任意 $`f\in\mathscr H`$，取

```math
w=A_*^{-1}Jf.
```

实际物理坐标下，它满足

```math
Pw=f
```

并具有二维出射条件。

因为 $`\chi f=0`$，

```math
P(\chi w)=Bw.
```

又因为 $`\chi w`$ 在所有障碍附近为零，可以补零为整个平面的出射函数。因此

```math
\mathcal R_\infty Bw=\chi w.
```

从而

```math
K_\infty A_*^{-1}Jf
=C\chi w=0.
```

这就证明

```math
\boxed{
I+K_\infty A_*^{-1}J=I.
}
\tag{44}
```

所以式 (43) 在二维基点处的块算子严格可逆。

这里甚至不需要首先证明完整的 $`K_\infty`$ 是小算子。它在辅助源解空间上的复合作用精确为零。

### A.3 统一扰动估计

由分离核引理，

```math
\|K_R-K_\infty\|_{\mathscr E\to\mathscr H}
=O(R^{-1/2}).
```

拉回后的势和入射满足

```math
\|A_R(a)-A_\infty(a)\|=O(R^{-2}),
```

```math
\|b_R(a)-b_\infty(a)\|=O(R^{-1}).
```

这些估计可在一个统一的复化参数邻域成立，原因如下：

1. $`DF_a`$ 是参数的解析函数，且在基点附近可逆。
2. $`(DF_a)^{-1}`$ 可以在 $`L^\infty`$ 矩阵代数内作 Neumann 展开。
3. 实、虚形状分量分别复化，所有出现的实线性运算按其复化延拓处理。
4. 运动区域内 $`\beta=1`$，因而不会发生对非解析截断函数的运动复合。
5. $`R+Y_a`$ 在固定复化邻域内与零保持一致距离，故逆平方势及入射权的幂级数一致收敛。
6. 两个过渡环上的映射固定，源注入及 $`B,C`$ 均不依赖参数。

记式 (43) 的块算子为 $`\mathbb A_R(a)`$。缩小固定参数邻域后，

```math
\|\mathbb A_\infty(a_*)^{-1}
(\mathbb A_R(a)-\mathbb A_\infty(a_*))\|<1/2.
```

故存在独立于充分大 $`R`$ 的统一逆界，并且

```math
\sup_a
\|\mathbb A_R(a)^{-1}-\mathbb A_\infty(a)^{-1}\|
=O(R^{-1/2}).
```

最终得到

```math
\boxed{
\sup_a
\left(
\|w_R(a)-w_\infty(a)\|_{H^1}
+\|f_R(a)\|_{\mathscr H}
\right)
=O(R^{-1/2}).
}
\tag{45}
```

二维极限的校正源为零，这是同一个截断恒等式对非零边界数据的结果。

由固定复化邻域上的 Cauchy 估计，对任意固定阶 $`j`$ 和稍小参数邻域，

```math
\boxed{
\sup_a
\|D_a^j(w_R-w_\infty)\|_{H^1}
\le C_jR^{-1/2}.
}
\tag{46}
```

尤其包含随后需要的

```math
D_g\partial_h^\nu(w_R-w_\infty),
\qquad |\nu|\le s.
```

## 附录 B　外端迹和高频导数

### B.1 局部平移参数的合法性

取人工端 $`P_g(T+i\theta)`$ 附近的参考领圈，在该领圈上令

```math
F_{g,\tau,h}=F_{g,\tau}+h,
```

并在更大的领圈内光滑截断平移。

对于实参数 $`h`$，这一变化不改变任何实际障碍。由于参考映射在两个环附近也固定，物理辅助解及校正源不随 $`h`$ 变化。

因此在小领圈内，

```math
\partial_h^\nu
\left[W_{R,g,\tau}\circ F_{g,\tau,h}\right]_{h=0}
=(\partial_X^\nu W_{R,g,\tau})\circ F_{g,\tau},
\tag{47}
```

其中 $`W`$ 表示局部归一化总场。

左侧由式 (46) 在 $`H^1`$ 中有统一控制。右侧的等式可先对光滑物理场逐点验证，再由拉回后的 $`H^1`$ 等式识别。

取迹，定义

```math
Z_{\nu,R}
=(\partial_X^\nu W_{R,g,\tau})
\circ P_{g,\tau}(T+i\cdot).
```

便有

```math
\|Z_{\nu,R}-Z_{\nu,\infty}\|_{C^1_gH^{1/2}}
=O(R^{-1/2})
```

对所有所需的 $`|\nu|\le s`$ 成立。

### B.2 严格的升阶归纳

令

```math
\Gamma=P_{g,\tau}(T+i\cdot).
```

有

```math
\Gamma'\in H^{s-1}.
```

链式法则给出

```math
\partial_\theta Z_{\nu,R}
=\sum_{j=1}^2
Z_{\nu+e_j,R}\Gamma'_j.
\tag{48}
```

对导数总阶作归纳，得到

```math
\boxed{
\|Z_{\nu,R}-Z_{\nu,\infty}\|_{C^1_gH^q}
\le C_qR^{-1/2},
\quad |\nu|+q\le s,\quad q=0,\ldots,s.
}
\tag{49}
```

- $`q=0`$ 由平移参数的迹估计成立。
- 假设对 $`q-1`$ 成立。
- 因为 $`q-1\le s-1`$，一维乘法

```math
H^{s-1}\times H^{q-1}\to H^{q-1}
```

  有界。
- 将式 (48) 分别用于差值及参数导数，得到

```math
\partial_\theta(Z_{\nu,R}-Z_{\nu,\infty})
  =O_{C^1_gH^{q-1}}(R^{-1/2}).
```

- 结合低阶范数，即得 $`H^q`$ 估计。

当 $`\nu=0,q=s`$ 时，

```math
\boxed{
\|Z_R-Z_\infty\|_{C^1_gH^s}
=O(R^{-1/2}).
}
\tag{50}
```

解析性也可以严格获得。利用

```math
u\mapsto(u,\partial_\theta u)
```

把 $`H^q`$ 识别为 $`H^{q-1}\times H^{q-1}`$ 中的闭图子空间，每轮归纳都在有界线性映射和连续乘法下保持解析性。

该论证没有假设运动 Sobolev 复合算子本身可微。

### B.3 形状微分是否额外损失一阶？

令

```math
M_R=G_>C_{R,g}.
```

实际高模满足

```math
(I-M_R)W_R=E_>Z_R+M_RV_{R,<}.
```

而

```math
\|M_R\|\le c<1.
```

关于任意形状方向 $`h`$ 求导，

```math
\begin{aligned}
(I-M_R)D_gW_R[h]
={}&E_>D_gZ_R[h]\\
&+D_gM_R[h](V_{R,<}+W_R)\\
&+M_RD_gV_{R,<}[h].
\end{aligned}
\tag{51}
```

其中

```math
D_gM_R[h]=G_>D_gC_{R,g}[h].
```

由于

```math
D_gC_{R,g}[h]\in\mathcal B_{s-1}
```

且范数由 $`C\|h\|_{\mathcal X}`$ 控制，式 (51) 的右侧仍全部位于 $`\mathcal B_s`$。

此外，

```math
\|M_R-M_\infty\|_{C^1_g}
=O(R^{-2}),
```

```math
\|Z_R-Z_\infty\|_{C^1_gH^s}
=O(R^{-1/2}),
```

```math
\|V_{R,<}-V_{\infty,<}\|_{C^1_g\mathcal B_s}
=O(R^{-1/2}).
```

故分别对原方程和微分方程求差，

```math
\|W_R-W_\infty\|_{C^1_g\mathcal B_s}
=O(R^{-1/2}).
```

## 附录 C　弱通量

令

```math
V=V_{R,g_R},
\qquad
-\Delta_{\sigma,\theta}V=CV.
```

在半柱

```math
\mathcal C_L=(0,L)\times\mathbb T
```

上定义

```math
\Psi(\sigma,\theta)=\frac{\sigma}{L}e^{-i\theta}.
```

则由弱 Green 公式，

```math
\int_{\mathbb T}e^{-i\theta}V_\sigma(L,\theta)d\theta
=
\int_{\mathcal C_L}
(\nabla V\cdot\nabla\Psi-CV\Psi).
\tag{52}
```

右侧关于

```math
(V,C)\in H^1\times L^\infty
```

连续。

所以只需要已经证明的无权 $`H^1`$ 收敛和系数一致收敛，就能得到通量因子收敛。

投影解满足

```math
V(L,\theta)=ic_RJ_1'(b)e^{i\theta}.
```

实势通量给出

```math
0=-c_RJ_1'(b)
\Re\int e^{-i\theta}V_\sigma(L,\theta)d\theta.
```

基态的最后一个因子为

```math
2\pi bJ_1'(b)\ne0.
```

先选二维装置足够接近基态，再取 $`R`$ 足够大，便有

```math
\left|
\Re\int e^{-i\theta}V_\sigma(L,\theta)d\theta
\right|\ge c_0>0.
```

故

```math
\boxed{c_R=0.}
```
