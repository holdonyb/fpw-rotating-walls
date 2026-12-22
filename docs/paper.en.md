# Rotating two nodal walls in single-wave sound-soft scattering

**Abstract.** A planar radiating field cannot, in general, be rotated into a radiating field in space. We compare free outgoing kernels between two separated annuli and introduce a source on the inner annulus whose exact cancellation enforces the physical radiation condition. The projected zero-trace equation then converges with its shape derivative in a space of exactly the required exponential width. This continues a fixed finite planar apparatus to each dimension $`n\ge3`$.

The [Lean theorem](../bridge/AllDimensions.lean) establishes nonuniqueness in the obstacle class below. This paper uses the outgoing boundary operator on an artificial circle. The formal construction uses an auxiliary disk, three transition regions and a genuine radiating volume potential. The [verification record](verification.md) distinguishes the common conclusion from the two implementations.

## 1. Statement and planar input

**Theorem.** Fix an integer $`n\ge3`$, $`k>0`$, and $`d\in S^{n-1}`$. There are two obstacles $`D_-=B\sqcup H`$ and $`D_+=B\sqcup O`$ with $`\overline H\subset O`$, where $`B`$ is a nonempty finite union of common passive components. In each obstacle the bounded open components have pairwise disjoint closures, regular real analytic boundaries, and the topology of $`B^2\times S^{n-2}`$. Both exteriors are connected. For the single incident wave $`e^{ikd\cdot z}`$, the outgoing Dirichlet total fields coincide on the exterior of the larger obstacle. Their complex far fields coincide in every observation direction.

We use the finite-apparatus estimates in [the planar paper, Sections 1–3](https://github.com/holdonyb/fpw-two-walls/blob/ecb4057/docs/paper.en.md). We spell out the derivative consequence needed here. For now take $`k=1`$, $`d=e_1`$.

Let $`a,b`$ be the first two positive zeros of $`J_1`$, put $`L=\log(b/a)`$, $`T=2L`$, $`A=ae^T`$, and fix an integer $`s\ge6`$. On the cylinder $`0\le\sigma\le T`$, write $`\xi=\sigma+i\theta`$ and set

```math
P_g(\xi)=ae^\xi(1+g(\xi)),\qquad g(\xi)=\sum_m g_m e^{m\xi},\qquad g_0\in\mathbb R.
```

The real input and output spaces have squared norms

```math
\|g\|_X^2=\sum_m\langle m\rangle^{2s}(1+e^{2mT})|g_m|^2,\qquad
\|f\|_Y^2=\sum_m\langle m\rangle^{2s}e^{2L|m|}|f_m|^2 .
```

Here $`\langle m\rangle=(1+m^2)^{1/2}`$. On a small ball the chart is a conformal embedding. Its end at zero and its middle enclose domains $`H_g\Subset O_g\Subset B_{2A}`$. Indeed the displacement from the round annulus has small Lipschitz norm and extends across both ends by radial cutoffs to a globally small Lipschitz displacement. The sum with the identity is bi-Lipschitz.

Let $`\Pi`$ delete only the imaginary part of the constant Fourier coefficient. Let $`v`$ be a regular Helmholtz field on $`B_{4A}`$, with the $`L^2`$ norm there. Denote the outgoing correction for boundary data $`-v`$ on the inner curve by $`s_g[v]`$. Define

```math
S(g,v)=\Pi\left[\frac{e^{-i\theta}}{J_1'(b)}(v+s_g[v])(P_g(L+i\theta))\right].
```

The planar result gives real analyticity into $`\Pi Y`$ and invertibility of $`D_1S`$ at $`g=0,\ v_0=J_1(r)e^{i\theta}`$. In particular, with $`r_j=H_j^{(1)}(b)/H_j^{(1)}(a)`$ and $`C=aJ_1'(a)/J_1'(b)`$, the two rows for mode pair $`\pm m`$, $`m>0`$, in scaled real-displacement coordinates are

```math
(-Ce^{mL}r_{m+1},b),\qquad(-Ce^{mL}\overline{r_{m-1}},b).
```

Their first entries stay separated by strict decrease of $`|r_j|`$ and the limits $`e^{mL}r_{m\pm1}\to e^{\mp L}`$. The real constant multiplier is $`b(1-r_1^2)\ne0`$. Write $`g=\mathcal G(v)`$ for the local projected solution and shrink the neighborhoods so that $`D_1S`$ remains invertible.

For clarity, the array radius is $`R_0=N/5`$, independent of the new rotation parameter $`R`$. At angles $`\theta_j=2\pi j/N`$ put disks at $`R_0 e^{i\theta_j}`$ of radii

```math
\exp[-\pi N/(2M\sqrt{R_0}h_j)],\qquad
h_j=2+\cos(\theta_j-R_0\cos\theta_j).
```

Let $`K_N`$ return the exact outgoing disk correction restricted to the central ball. For $`p=e^{ix}`$, put

```math
\lambda=-M\sqrt{2/\pi}\,e^{iR_0-i\pi/4}/2,\quad
T_gv=K_Ns_g[v],\quad v(g)=(I-T_g)^{-1}(p+K_Np)/\lambda .
```

The two planar bounds are $`O(M^{-1})+O_M(N^{-1/6})`$ for the distance of the free normalized background from $`v_0`$, and $`O_M(R_0^{-1/2})`$ for $`T_g`$ and its first shape derivative. Choose $`M`$, then a finite $`N`$, so that the map $`\mathcal G\circ v`$ preserves a closed small ball with derivative norm below $`1/2`$. Freeze all these choices. Write $`g_*`$ for its fixed point.

For every nearby shape, the common disk correction driven by $`p+\lambda s_g[v(g)]`$, added to $`p`$, equals $`\lambda v(g)`$ on the central ball. This follows by multiplying the feedback equation by $`\lambda`$. The resulting outgoing field satisfies the physical data at the inner obstacle and all the disks. Thus the projected full-device trace divided by $`\lambda`$ is precisely $`\Phi_\infty(g)=S(g,v(g))`$. Differentiating $`S(\mathcal G(v),v)=0`$ gives

```math
D\Phi_\infty(g_*)=D_1S(g_*,v(g_*))
[I-D\mathcal G(v(g_*))Dv(g_*)].
```

Both factors are invertible. The contraction estimate is essential for the second factor.

## 2. Free radiation in a meridian plane

Write $`z=(x,z')`$, $`\rho=|z'|=R+y`$, $`X=(x,y)`$, $`\mu=(n-2)/2`$, $`q=(\rho/R)^\mu`$. For axisymmetric fields the radial part of the Laplacian is $`\partial_\rho^2+2\mu\rho^{-1}\partial_\rho`$. Differentiation gives

```math
q(-\Delta_n-1)U=(P+Q_R)qU,\qquad
P=-\Delta_2-1,\qquad Q_R=\mu(\mu-1)/(R+y)^2 .
```

The incident field becomes $`p_R=q e^{ix}`$. On fixed bounded sets, in every fixed smooth norm, $`Q_R=O(R^{-2})`$ and $`p_R-p=O(R^{-1})`$.

Define $`\mathcal R_R f`$ by lifting $`q^{-1}f`$ to an axisymmetric compact source away from the axis, applying the genuine outgoing free inverse in space, then multiplying by $`q`$. Write

```math
G_n(r)=\frac i4(2\pi r)^{-(n-2)/2}H^{(1)}_{(n-2)/2}(r),\quad D=|X-Y|,\quad H=2\sqrt{\rho\rho'} .
```

The angular Jacobian including the two conjugating factors is $`(\rho\rho')^\mu |S^{n-3}|\sin^{n-3}\varphi\,d\varphi`$. Substitution of $`t=H\sin(\varphi/2)`$ gives the kernel with respect to planar area

```math
K_{n,R}=|S^{n-3}|\int_0^H t^{n-3}(1-t^2/H^2)^{(n-4)/2}G_n(\sqrt{D^2+t^2})\,dt .
```

**Separated-kernel lemma.** On every product of two fixed positively separated compact sets, $`K_{n,R}-G_2(D)=O(R^{-1/2})`$ in every fixed $`C^j`$ norm.

Insert a polynomial $`p(u)`$, $`u=t^2/H^2`$, into the integral and call the result $`I_n[p]`$. Work first on slightly larger separated neighborhoods, where $`0<\delta\le D\le C`$ and $`H\asymp R`$. In three dimensions write $`s_t=\sqrt{D^2+t^2}`$ and $`w=p(u)(1-u)^{-1/2}`$. The integrand including its constant is $`e^{is_t}w/(2\pi s_t)`$. For $`0<t<H/2`$ we have $`|w-p(0)|\le Ct^2/H^2`$ and $`|w'|\le Ct/H^2`$. Integrate the difference absolutely up to 1 and by parts using $`e^{is_t}/s_t=(it)^{-1}\partial_t e^{is_t}`$ thereafter. The error on this half is $`O(H^{-1})`$. On $`[H/2,H-1]`$,

```math
|w|\le C\sqrt{H/(H-t)},\quad |w'|\le C\sqrt H(H-t)^{-3/2}.
```

The supremum and total variation of $`w/t`$ are $`O(H^{-1/2})`$. The last unit interval costs $`O(H^{-1/2})`$ by absolute integration. The unweighted infinite tail from $`H/2`$ costs $`O(H^{-1})`$. Substitution $`t=D\sinh v`$ gives the limiting integral

```math
(2\pi)^{-1}\int_0^\infty e^{iD\cosh v}dv=(2\pi)^{-1}K_0(-iD)=G_2(D).
```

The same integration by parts with $`i`$ replaced by $`i-\epsilon`$ controls the Abel limit uniformly. See the [integral](https://dlmf.nist.gov/10.32.E9) and [connection formulas](https://dlmf.nist.gov/10.27.E8).

By the [Hankel recurrences](https://dlmf.nist.gov/10.6), $`G_{n+2}=-G_n'/(2\pi r)`$. In dimension four, integration by parts gives

```math
I_4[p]=p(0)G_2(D)-p(1)G_2(s_H)+\int_0^H(2t/H^2)p'(u)G_2(s_t)dt .
```

The last two terms are $`O(H^{-1/2})`$ by the [large-argument expansion](https://dlmf.nist.gov/10.17.E5). For $`n\ge3`$, differentiate $`t^{n-2}(1-u)^{(n-2)/2}p(u)`$ in the analogous integration by parts. Both boundary terms vanish, and even at $`n=3`$ the singular derivative at the upper end is integrable. Using $`(n-2)|S^{n-1}|=2\pi|S^{n-3}|`$ gives

```math
I_{n+2}[p]=I_n[(1-2u)p+2u(1-u)p'/(n-2)] .
```

The new polynomial has the same value at zero. Induction proves the function estimate. For derivatives, symmetry and the two homogeneous equations imply that $`E=K_{n,R}-G_2(D)`$ solves

```math
(P_X+P_Y+Q_R(X)+Q_R(Y))E=-(Q_R(X)+Q_R(Y))G_2(D).
```

Interior elliptic estimates on nested product neighborhoods and Sobolev embedding finish the proof. No moving endpoint is differentiated.

## 3. Two cutoffs and the physical outgoing field

Enclose all disks and all small central deformations in one fixed circle. Further out choose two fixed annuli with disjoint closures. Let $`\alpha`$ fall from one to zero in the first, and $`\chi`$ rise from zero to one in the second. Let $`\beta=1`$ on a neighborhood of the full inner region through both transitions and vanish outside a still larger circle. Set $`Q^c=\beta Q_R`$, extended by zero beyond its fixed support. For $`f\in L^2`$ on the first annulus solve the auxiliary planar outgoing problem

```math
(P+Q^c)w=f,\qquad w=-p_R \quad\text{on all physical walls of the smaller obstacle}.
```

Here the meridian walls are those of the disks and the inner domain. Put $`B=[P,\chi]`$, $`C=[P,1-\alpha]`$. For

```math
s_R=(1-\chi)w+(1-\alpha)\mathcal R_RBw
```

the residual is exactly $`f+C\mathcal R_RBw`$. Indeed the first term contributes $`f-Bw`$, the second $`Bw+C\mathcal R_RBw`$, since $`\alpha=0`$ on the support of the derivatives of $`\chi`$. The cut potential agrees with the full one wherever $`1-\chi\ne0`$.

Here is a simultaneous solution with estimates. Truncate at a fixed circle outside the support of $`\beta`$ using the planar outgoing Dirichlet-to-Neumann operator. Invertibility at the planar base shape follows by a coercive shift and compactness of the mass perturbation. The outgoing multipliers $`H_j'(r)/H_j(r)`$ have negative real part, positive imaginary part and order at most one. The imaginary part forces the outer trace of a homogeneous solution to vanish. The normal trace then vanishes and unique continuation finishes the argument.

Use a fixed reference domain with a bi-Lipschitz chart equal to the conformal deformation on the central strip and the identity near every disk, both annuli and the outer circle. Write $`A_R`$ for the weak operator including the obstacle traces, from $`H^1`$ to the dual of the zero-obstacle-trace space times $`H^{1/2}`$ on the obstacle walls. Let $`J`$ inject the first-ring source and set $`K_R=C\mathcal R_RB`$. The coupled problem is

```math
\begin{pmatrix}A_R&-J\\ K_R&I\end{pmatrix}\binom wf=\binom{b_R}0 .
```

Here $`b_R`$ consists of zero volume data and the pulled back negative incident trace. In the planar limit $`P(\chi w)=Bw`$ for any solution with first-ring source, regardless of its inner trace. Extend by zero through the obstacles. Free outgoing uniqueness gives $`\mathcal R_\infty Bw=\chi w`$, hence $`K_\infty A_\infty^{-1}J=0`$. The Schur complement is exactly the identity and the limiting correction source is zero. At finite radius the corresponding identity contains the additional term $`+\mathcal R_\infty(\chi Q^cw)`$, supported at the source end away from the first ring and of order $`O(R^{-2})`$ there.

The kernel lemma gives $`\|K_R-K_\infty\|=O(R^{-1/2})`$ from $`H^1`$ to the source space. Only the two separated annuli occur. In reference coordinates the principal coefficient is $`(\det DF)DF^{-1}DF^{-T}`$, with $`F`$ the chart. The mass coefficient is $`(1-Q^c\circ F)\det DF`$. Thus the differences of $`A_R`$ and $`b_R`$ from their limits are $`O(R^{-2})`$ and $`O(R^{-1})`$, respectively.

These bounds hold on one small complexification of the real parameter ball. Indeed the chart has analytic dependence in $`W^{1,\infty}`$, matrix inversion is given locally by a Neumann series, and $`\beta=1`$ wherever the coordinates move. The denominators $`R+Y`$ stay uniformly away from zero. The same statements hold with two additional deformations, a small central rotation and a constant translation near the artificial terminal curve cut off inside a source-free collar. All are the identity on the two annuli. Real coordinates are complexified separately. The inverse of the block matrix therefore exists by a common Neumann series. The resolvent identity followed by Cauchy estimates on a smaller ball gives, for each fixed parameter derivative order $`j`$,

```math
\|D^j(w_R-w_\infty)\|_{H^1}+\|D^jf_R\|_2=O_j(R^{-1/2}).
```

The first norm is on the bounded reference domain. In particular the residual vanishes exactly.

Near the axis and sufficiently far from the origin, $`q^{-1}s_R`$ is literally the outgoing $`n`$-dimensional convolution with the rotated source $`q^{-1}Bw`$. Its support as a source is compact and disjoint from the axis for each fixed large $`R`$. The convolution is smooth across the axis, including in dimension three where the conjugated potential is critical. Its radiation satisfies

```math
\sup_{\omega\in S^{n-1}}r^{(n-1)/2}|(\partial_r-i)(q^{-1}s_R)(r\omega)|\to0.
```

There is no radiation condition imposed at a fictitious planar infinity on the final field. The physical total field is $`U=e^{ix}+q^{-1}s_R`$.

## 4. The endpoint and the exact exponential width

Pull back $`(p_R+s_R)/\lambda`$ by $`P_g`$ and call it $`V`$. Then

```math
-V_{\sigma\sigma}-V_{\theta\theta}=C V,\quad V(0)=0,\quad
C=|P'_g|^2(1-Q_R\circ P_g).
```

The preceding estimate gives $`C^1`$ convergence in the shape variable with values in $`H^1`$ on the cylinder. We need the stronger terminal estimate in $`H^s`$.

Place a translation $`h`$ in a reference collar of the terminal curve $`\Gamma=P_g(T+i\cdot)`$, cutting it off away from the collar. This changes no physical domain or source. On the collar the translated pullback is exactly $`W(\Gamma+h)`$ on the trace circle, where $`W=(p_R+s_R)/\lambda`$. Differentiating in $`h`$ recovers each physical derivative of $`W`$ in pulled back $`H^1`$. The mixed estimates of Section 3 allow one further shape derivative. Hence $`Z_\nu=(\partial^\nu W)\circ\Gamma`$ has the difference bound $`O(R^{-1/2})`$ in $`C_g^1L^2`$ for $`|\nu|\le s`$, by the ordinary trace theorem. Since

```math
\partial_\theta Z_\nu=\sum_{j=1}^2 Z_{\nu+e_j}\Gamma'_j ,
```

and $`H^{s-1}`$ multiplies $`H^{q-1}`$ for $`1\le q\le s`$, induction gives the same estimate in $`C_g^1H^q`$ whenever $`q+|\nu|\le s`$. The closed graph of differentiation gives analytic dependence at each increment. In particular $`Z=V(T)`$ has the required full terminal order.

Put $`d(\sigma)=\min(\sigma,T-\sigma)`$ and use the norm

```math
\|u\|_{\mathcal B_q}^2=\sum_m\langle m\rangle^{2q}
\left(\sup_\sigma e^{|m|d(\sigma)}|u_m(\sigma)|\right)^2 .
```

For $`q>1/2`$ this is an algebra by convolution of the nonnegative Fourier envelopes and the embedding of weighted square-summable sequences in $`\ell^1`$. The one-sided exponential modes give $`P_g\in\mathcal B_s`$, $`P_g'\in\mathcal B_{s-1}`$. Expand $`(1+\Im P_g/R)^{-2}`$ by its convergent series in the algebra. The coefficient difference is $`O(R^{-2})`$ in $`C_g^1\mathcal B_{s-1}`$.

Fix a large integer $`K`$. The measured modes $`|m|\le K`$, denoted $`V_<`$, converge with the stated rate in $`\mathcal B_s`$ by one-dimensional Sobolev embedding. On the remaining modes the zero-end inverse $`G_>`$ of $`-\partial_\sigma^2+m^2`$ has kernel bounded by $`e^{-|m||\sigma-t|}/(2|m|)`$. The Lipschitz constant of $`d`$ is one, so the weighted integral costs at most $`T/(2|m|)`$. This gains exactly one polynomial order. For the radial $`C_0=a^2 e^{2\sigma}`$ the norm of $`G_>C_0`$ on $`\mathcal B_s`$ is at most $`T\sup C_0/(2(K+1))`$. Choose $`K`$ large first and the original shape ball small next, then increase $`R`$, so that $`\|G_>C\|<1/2`$. This smallness can be arranged before fixing the planar array.

The harmonic lift $`E_>Z`$ has multiplier bounded by $`e^{-|m|(T-\sigma)}`$. Solve

```math
(I-G_>C)W=E_>Z+G_>CV_<.
```

The physical high modes solve the same equation in unweighted $`L^2`$, where the difference operator has norm at most $`\|C\|_\infty/(K+1)^2<1`$. Equality extends to each latitude by continuity of each coefficient. Differentiating the displayed equation adds a source $`G_>(D_g C)(V_<+W)`$ of full output order. The uniform inverse bound and the difference estimates now yield $`V_R-V_\infty=O(R^{-1/2})`$ in $`C_g^1\mathcal B_s`$. Real analyticity follows from the same inverse. Since $`d(L)=L`$ and a fixed frequency shift is bounded in $`Y`$,

```math
\Phi_R(g)=\Pi\left[e^{-i\theta} V_R(L,\theta)/J_1'(b)\right]
\quad\text{satisfies}\quad
\|\Phi_R-\Phi_\infty\|_{C^1(\mathcal U;\Pi Y)}=O(R^{-1/2})
```

on a fixed neighborhood of $`g_*`$.

## 5. Exact cancellation and real analyticity

Write $`D_*=D\Phi_\infty(g_*)`$. On a sufficiently small fixed closed ball about $`g_*`$, the map $`g\mapsto g-D_*^{-1}\Phi_R(g)`$ is a contraction into itself for all sufficiently large $`R`$. Its fixed point $`g_R`$ is within $`O(R^{-1/2})`$ of $`g_*`$, and $`D\Phi_R(g_R)`$ remains invertible. The remaining trace is $`icJ_1'(b)e^{i\theta}`$ for real $`c`$. As $`C`$ is real, the imaginary part of Green's identity on the half cylinder yields

```math
0=-cJ_1'(b)\Re\int e^{-i\theta} V_\sigma(L,\theta)\,d\theta.
```

The last factor is $`2\pi bJ_1'(b)\ne0`$ at the reference wave. For continuity test the weak equation against $`\Psi=(\sigma/L)e^{-i\theta}`$. The integral is $`\int(\nabla V\cdot\nabla\Psi-CV\Psi)`$, continuous in $`H^1\times L^\infty`$. First choose the planar apparatus close enough, then $`R`$ large enough. Thus $`c=0`$ exactly.

The middle latitude is analytic by interior holomorphy. At the inner end use the auxiliary chart $`e^{-i\tau}P_g`$ on the central strip with its displacement cut off before reaching any disk. Keep the physical axis, disks and incident field fixed. The potential in this chart is evaluated at the rotated point, with no rotational invariance assumption. Sections 3 and 4 give joint real analyticity of the projected equation in $`g,\tau`$. Its invertible partial derivative gives a unique analytic solution branch near $`(g_R,0)`$. Now $`g_R^\tau(\xi)=g_R(\xi-i\tau)`$ is a continuous orbit in $`X`$, preserves the real constant convention and satisfies

```math
e^{-i\tau}P_{g_R^\tau}(\xi)=P_{g_R}(\xi-i\tau).
```

Both physical curves are unchanged. Full zero traces were already proved, so this orbit solves the auxiliary equation. Local uniqueness identifies it with the analytic branch. The $`j`$-th orbit derivative yields the bound $`\|(|m|^j g_{R,m})_m\|_X\le Cj!r^{-j}`$. Summing with weights $`\epsilon^j/j!`$ for $`0<\epsilon<r`$ supplies extra exponential decay at the inner end. Both curves are regular by smallness of the deformation.

## 6. The actual obstacles

Rotate each meridian domain by $`(x,y,\omega)\mapsto(x,(R+y)\omega)`$. Throughout their closures $`R+y>R/2`$. The inverse uses $`|z'|-R`$ and $`z'/|z'|`$, so the walls are regular analytic and the components have the asserted product topology. Spatial distances dominate meridian distances. Strict central nesting and separation are preserved. In the meridian half-plane, paths can detour around finitely many disjoint closed Jordan domains in disjoint collars. Away from the axis the exterior is the product of this connected set with $`S^{n-2}`$, which is connected. The free axis joins it by short segments.

The smaller obstacle has the physical solution from Section 3. Its trace also vanishes on the larger central wall and all common components. Restriction and outgoing uniqueness identify the larger solution with that restriction. For general data choose $`Qe_1=d`$ with $`Q`$ orthogonal and map each obstacle by $`k^{-1}Q`$. The field becomes $`U(kQ^Tz)`$. The weighted radiation remainder is multiplied by $`k^{1-(n-1)/2}`$ at radius $`kr`$, so it still vanishes uniformly. Equality of the exterior fields implies equality of every complex far-field coefficient.

The construction leaves open the questions with one obstacle component, with ball-like components, or without common components. In particular each component retracts onto $`S^{n-2}`$ and cannot be a ball.
