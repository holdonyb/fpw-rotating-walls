# Five ways the argument could fail

## 1. Can the zero disappear after rotation?

Adding a positive constant to $`x^2=0`$ destroys its real root. The derivative at the final finite device matters. With independent background write the shape as $`\mathcal G(v)`$. Restoring $`v(g)`$ adds a factor $`I-D\mathcal G Dv`$ to the full linearization. The Neumann inverse uses smallness of the derivative of the round trip. Read Sections 1.3 and 3 of the planar argument together.

## 2. Could the opposite hemisphere add another leading term?

Put $`t=H\sin\theta`$, $`b=H\sin\theta\cos\theta`$, $`u=\sin^2\theta`$. The angular integration weight becomes $`H b^{n-3}d\theta`$. With $`m=n-2`$, the product rule gives

```math
\frac{d}{d\theta}\{b^mp(u)\}=m H b^{m-1}
\left((1-2u)p(u)+\frac{2u(1-u)}m p'(u)\right).
```

At both ends $`b=0`$ and $`m\ge1`$. The five- and six-dimensional integrals both acquire $`1-2u`$. Starting in dimension seven, use $`m=3`$ then $`m=1`$ to get $`1-8u(1-u)`$. The examples detect a lost weight and a missing derivative, respectively. The three-dimensional endpoint only decays as $`O(H^{-1/2})`$ in the original coordinate. An appeal to absolute dominated convergence would fail.

## 3. Does the auxiliary source become a physical transmitter?

Inspect the residual on the first annulus. It is $`f+[P,1-\alpha]\mathcal R_R[P,\chi]w`$. The coupled system requires this sum to vanish exactly. Next inspect the axis. In three dimensions the conjugated potential is singular and the meridian equation alone would not select the axis branch. Near the axis the unconjugated scattered field equals a smooth spatial convolution, excluding a logarithmic singularity. Take the observation radius to infinity only after fixing a finite $`R`$.

## 4. Can an ordinary trace give the critical width?

An ordinary $`H^1`$ trace only gives $`H^{1/2}`$. Local translations on a terminal collar recover physical derivatives by parameter differentiation. Chain rules then raise angular regularity one order at a time. The high modes still need a separate solve and identification with the unweighted solution. The final width test is the factor $`e^{|m|(d(x)-d(y)-|x-y|)}`$ in the modal Green estimate. Its exponent must be nonpositive.

## 5. Was analyticity assumed at the inner wall?

The shift orbit of a general shape is merely continuous. Rotate the central chart in an auxiliary equation while keeping the physical axis, disks and incidence fixed. Evaluate the potential at its new argument. Obtain an analytic branch by the inverse theorem first. Then identify the continuous orbit by full zero traces and local uniqueness. This supplies exponential Fourier decay. The real-potential flux must first eliminate the scalar residual.

This audit is part of the same research process. It records challenges and repairs. There has been no external peer review. The [Lean guide](lean.en.md) locates the unconditional theorem and the check against a separate statement.
