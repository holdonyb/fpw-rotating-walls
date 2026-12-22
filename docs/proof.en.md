# Why compare only two annuli away from the obstacles?

## 1. What changing the wall can hide

Let $`U`$ be the total field outside the smaller obstacle. After filling up to the outer wall, every point in the new exterior remains in the old one. The differential equation still holds there. The incident field has not changed and neither has the scattered field far away. Only the newly exposed boundary needs checking. If $`U`$ already vanishes there, every condition survives. Restriction thus turns two scattering problems into one solve and one extra trace.

Think backwards. For an arbitrary inner wall a complex exterior field usually has isolated zeros. To make a full curve vanish one must be able to adjust all the ripples of the inner wall. For the planar reference $`J_1(r)e^{i\theta}`$, two radial zeros already supply two circles. But that reference field involves many incident directions. The planar device illuminates a distant array of passive disks with one wave. Their return field brings the central background close to the reference, and the inner wall is then adjusted to make the outer trace exactly zero.

## 2. Why the full feedback derivative matters

A shape change modifies the scattered wave and hence the wave returned by the disks. Let $`v(g)`$ be the effective background including this return, and let $`\mathcal G`$ solve the shape problem at a given background. Small feedback lets us solve $`g=\mathcal G(v(g))`$ by contraction. Existence alone is fragile. If a zero were as flat as the root of $`x^2=0`$, adding an arbitrarily small positive number could destroy the real root.

Differentiate $`S(\mathcal G(v),v)=0`$ and substitute the actual background to get

```math
D\Phi_\infty=D_1S(I-D\mathcal G\,Dv).
```

The planar mode matrices control the first factor. The second is invertible because the round-trip derivative has norm less than one. Both facts are needed for the final root to survive the perturbation introduced by rotation.

## 3. Which part of space handles radiation?

Draw the device and two surrounding transition annuli. The inner transition ends before the outer one begins. Along a ray the representation first consists of $`w`$, then gradually admits $`z`$. Across the gap it is $`w+z`$. After that $`w`$ is gradually removed, leaving only $`z`$.

Why does adding two cut-off fields fail by itself? The differential operator differentiates the cutoff. In one dimension, for $`P=-d^2/dx^2-1`$, the product rule gives

```math
P(\chi w)-\chi Pw=-\chi''w-2\chi'w'.
```

This error lives only where $`\chi`$ changes. Use it as a high-dimensional free source to create the genuinely outgoing field $`z`$. That choice cancels the second-ring error. Introducing $`z`$ in the first annulus produces a new error, so allow an adjustable source $`f`$ for $`w`$ there. The second row of the coupled system solves for it exactly. The final physical field has no sources on either annulus.

## 4. Why separation helps

If both the source and observer lie on a moving wall they may approach each other. A logarithmic kernel is already singular, and differentiating a distance introduces denominators. The kernel used here carries data only from the second annulus to the first. Both are fixed and positively separated. Its convergence concerns smooth functions. Shape derivatives enter the coefficients of an equation on a fixed reference domain.

## 5. Separate the three final checks

Each meridian point sweeps out a sphere. The section stays away from the axis, so no sphere collapses to a point. This gives the product topology. For analyticity first solve for the zero wall, then locally counter-rotate the coordinates. Two parametrizations of the same physical curve and local uniqueness of the implicit branch identify the shift orbit. Regularity at the axis and radiation at infinity follow from the same spatial free convolution. These checks answer different questions about shape, smoothness and propagation.
