# From a meridian to an outgoing wave in space

## 1. Why an infinite cylinder would fail

A planar solution extended by $`u(x,y,z)=u(x,y)`$ really does have zero second derivative in the third direction. Yet a nonzero scattered value stays constant as we travel along that direction with $`x,y`$ fixed. The obstacle also extends forever. Closing the extra direction into a circle eliminates the infinite length. We can calculate the price of curvature by differentiation.

![Rotation](figures/rotation.png)

## 2. Removing a first derivative

In dimension $`n`$ put $`\mu=(n-2)/2`$ and $`\rho=|z'|`$. Fix the axial coordinate and write $`U=\rho^{-\mu}V`$, omitting a constant scale. Differentiate twice.

```math
\begin{aligned}
U'&=\rho^{-\mu}V'-\mu\rho^{-\mu-1}V,\\
U''&=\rho^{-\mu}V''-2\mu\rho^{-\mu-1}V'+\mu(\mu+1)\rho^{-\mu-2}V .
\end{aligned}
```

Add $`2\mu U'/\rho`$ to the second line. The terms in $`V'`$ cancel. The remaining coefficient is $`\mu(\mu+1)-2\mu^2=-\mu(\mu-1)`$. The negative Laplacian flips the sign once more. The potentials in dimensions three, four, and five are respectively $`-1/(4\rho^2)`$, zero, and $`3/(4\rho^2)`$.

**Check.** If the potential vanishes in four dimensions, can we simply use the planar solution? The incident field becomes $`(1+y/R)e^{ix}`$ and the physical field must be smooth at the axis. One term in the free kernel accounts for this condition. For $`D=|X-Y|`$, reflection of the source about $`y=-R`$ increases the squared distance by $`4\rho\rho'`$. Hence

```math
K_4=G_2(D)-G_2(\sqrt{D^2+4\rho\rho'}).
```

The two terms cancel at the axis. On a fixed cross section the second term is of order $`R^{-1/2}`$. Estimating only the local potential would miss this larger global effect.

## 3. Why two joins can coexist

Try a scalar coupled system. Solve $`w-f=b`$, $`\epsilon w+f=0`$. Direct substitution gives $`w=b/(1+\epsilon)`$ and $`f=-\epsilon b/(1+\epsilon)`$. A small source can cancel the second equation exactly even at a nonzero $`\epsilon`$.

In the actual system the first row is $`Aw-Jf=b`$ and the second is $`Kw+f=0`$. Substituting $`w=A^{-1}(b+Jf)`$ gives

```math
(I+KA^{-1}J)f=-KA^{-1}b.
```

In the planar limit the radiation from the second annulus returns zero on the first. Apply free outgoing uniqueness to $`\chi w`$ on the whole plane. Since $`\chi`$ vanishes on the first annulus, the returned field vanishes there. Thus $`KA^{-1}J=0`$. In higher dimensions we need only control the error between separated annuli. This avoids differentiation of a singular kernel at a moving wall.

## 4. Why losing even a little exponential width matters

![Weighted modes](figures/width.png)

The plate shows the envelope $`e^{-m d(\sigma)}`$, where $`d(\sigma)=\min(\sigma,2L-\sigma)`$. It comes from the decaying branch of $`-u''+m^2u=0`$. Multiplication by $`e^{m d(\sigma)}`$ gives the right panel. This illustrates the norm. Actual physical modes need only obey the corresponding bound.

Take an input in a single angular mode. If transmission reduces its coefficient by $`e^{-mL}`$, recovery must multiply by $`e^{mL}`$. An error bounded only by $`\delta e^{-m(L-0.01)}`$ becomes bounded by $`\delta e^{0.01m}`$. At $`m=1000`$ this factor already exceeds 22,000. No fixed small $`\delta`$ controls all modes.

Use the triangle inequality $`d(\sigma)-d(t)\le|\sigma-t|`$. Sandwiching the Green kernel between the two weights leaves at most $`1/(2m)`$. Integration over length $`T`$ gives $`T/(2m)`$, enough to restore one angular derivative. Asking for a second derivative would exceed this estimate.

## 5. Removing the last real number

Multiply the equation by the conjugate field and integrate. Both the squared gradient and the real potential times the squared modulus are real. Taking imaginary parts leaves only boundary current. The inner trace vanishes. Substitute a remaining outer trace $`icJ_1'(b)e^{i\theta}`$ to obtain

```math
0=-cJ'_1(b)\Re\int_0^{2\pi} e^{-i\theta}V_\sigma(L,\theta)\,d\theta .
```

For the reference field $`J_1(ae^\sigma)e^{i\theta}`$ the last integral is $`2\pi bJ_1'(b)`$. The zero is simple, so this number is nonzero and stays so after sufficiently small perturbations. Hence $`c=0`$. We may now use the outer curve as a new sound-soft wall while keeping the entire common exterior field.
