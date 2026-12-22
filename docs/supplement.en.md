# An alternative endpoint estimate in dimension three

This proof gives a uniform estimate for the values of the angular kernel. It explains the tangent appearing in the formal development and avoids integration by parts at a singular endpoint.

## 1. Put the line and the circle in the same variable

Let $`D>0,\ H\ge1,\ A=1/(4\pi)`$. Let $`p`$ be any weight obtained from 1 by finitely many descent steps. Write

```math
r(t)=\sqrt{D^2+t^2},\quad W(t)=A e^{ir(t)}/r(t),\quad
t=H\sin\theta,\quad V(\theta)=H W(t).
```

Dropping the common sphere factor 2, the difference between the angular integral and the truncated line integral is

```math
\int_0^{\pi/2}(p(\sin^2\theta)-\cos\theta)V(\theta)\,d\theta .
```

Each descent preserves the constant term 1, so $`p(u)=1+u r_1(u)`$. The bracket is $`q(\theta)\sin^2\theta`$, where

```math
q(\theta)=r_1(\sin^2\theta)+\frac1{1+\cos\theta}.
```

Choose $`M>0`$ bounding both $`|q|`$ and $`|q'|`$ on the closed interval. Only the weight affects this constant.

## 2. Where to stop integrating by parts

Set $`b=(\pi/2)(1-H^{-1/2})`$. By concavity of cosine on the first quadrant, $`\cos b\ge H^{-1/2}`$. The phase primitive

```math
E(\theta)=A e^{ir(H\sin\theta)}/i,\qquad
E'(\theta)=H\sin\theta\cos\theta\, V(\theta)
```

turns the first integral into $`H^{-1}\int_0^b q\tan\theta\,E'(\theta)\,d\theta`$. The upper boundary term is at most $`M|A|/(H\cos b)`$ and the lower one vanishes. Since

```math
|(q\tan\theta)'|\le2M\sec^2\theta,\qquad \int_0^b\sec^2\theta\,d\theta=\tan b,
```

the first part costs at most $`3M|A|/\sqrt H`$. On the short remaining interval use $`|\sin\theta|\,|V(\theta)|\le |A|`$ directly. This costs $`\pi M|A|/(2\sqrt H)`$. Both bounds are independent of $`D`$.

## 3. The infinite tail

Put $`F(t)=A e^{ir(t)}/i`$, so $`F'=tW`$. For $`T\ge H>0`$,

```math
\int_H^T W(t)\,dt =\frac{F(T)}T-\frac{F(H)}H+\int_H^T\frac{F(t)}{t^2}\,dt .
```

The modulus is at most $`3|A|/H`$. Pointwise identification of the infinite line integral with half the planar kernel now suffices for the uniform rate. Application to the exterior problem still requires kernel normalization, sphere areas and spatial derivative estimates. One cannot differentiate a bound on values alone.

## 4. Planar decay from the line representation

For each $`D>0`$ the estimate above gives the Cauchy criterion for the truncated integral. Write $`L(D)`$ for the limit. Set $`H=\sqrt D`$. The first interval has length $`\sqrt D`$ and the integrand has modulus at most $`|A|/D`$. Adding the tail gives

```math
\sqrt D\,|L(D)|\le 4|A|,\qquad
G_2(D)=2L(D)\ \Longrightarrow\ \sqrt D\,|G_2(D)|\le 8|A|.
```

A [separate check](../lean/LineTest.lean) proves existence and this estimate. Identifying $`G_2=2L`$ under the usual Hankel normalization requires a separate argument. [LineProof](../lean/LineProof.lean) supplies it using the behavior at zero and outgoing radiation. This removes a separate planar decay assumption in dimension four and every higher even dimension.
