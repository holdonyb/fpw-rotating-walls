# What one wave can tell us

## 1. How much data is in one experiment?

Keep sending a wave from the same direction and measure the scattered wave all around the object. The incident direction $`d`$ and the wavenumber $`k`$ stay fixed. The receiver direction $`\hat z`$ ranges over the whole unit sphere. The complex far field retains both amplitude and phase. Even a continuous array of receivers still uses just one illumination.

In three dimensions the leading part of the scattered wave is

```math
u^s(r\hat z)=\frac{e^{ikr}}{r}\{F(\hat z)+O(1/r)\}.
```

When the two scattered fields coincide outside a ball, their functions $`F`$ agree pointwise by uniqueness of limits. The construction aims for this stronger form of agreement.

## 2. Why the sound-soft condition matters

On a sound-soft surface the incident and scattered waves must add to zero. If a solution contains another closed zero surface, one can fill in the region inside it. Its boundary already satisfies the required condition. For a sound-hard boundary the normal derivative must vanish instead, and the same zero values would have no such implication.

Real and imaginary parts explain the difficulty. In the plane, $`u(x,y)=x+iy`$ vanishes at a single point. For $`u(x,y)=x(1+iy)`$ the two parts share a whole line of zeros. The double-wall construction must impose many such constraints at once while solving the wave equation.

## 3. Which objects are allowed?

Revolve an open disk about an axis outside the disk in three dimensions. The result is the interior of a solid torus. Its central hole opens to the exterior. Finitely many such components can be separated, each with a real analytic boundary. Both obstacles may include the same small components that scatter the incident wave. They have no internal drive and introduce no extra incident directions.

Requiring one component or requiring every component to be a ball up to homeomorphism excludes this construction. The argument also leaves aside multiple frequencies, multiple incident waves and a prescribed small enclosing ball.
