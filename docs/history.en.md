# Development and checks of the construction

## Planar starting point

The two nodal circles of $`J_1(r)e^{i\theta}`$ give a starting picture. Using this entire field as the illumination would require a continuous distribution of directions. The planar construction produces a nearby central field with finitely many passive disks and solves the full zero-trace equation. The written argument refers to a [fixed revision of the planar project](https://github.com/holdonyb/fpw-two-walls/tree/ecb4057577e6951fcd70cc4dde974a1d3d394679).

## Why there are two radii

The array radius $`R_0=N/5`$ helps generate the central field. Choose a sufficiently accurate finite array, freeze each disk, the normalization and the projection, then introduce the distance $`R`$ to the axis. Error constants can therefore depend on the chosen array. A simultaneous limit of both radii would require further uniform estimates.

## Why the construction acquired two transition annuli

Comparing fundamental solutions on a moving wall mixes diagonal singularities with shape derivatives. Separated transitions use the high-dimensional free kernel only between two fixed sets a positive distance apart. Near the apparatus one still solves a planar exterior problem with a small potential. Radiation, wall regularity and feedback invertibility can then be examined separately.

## Revisions during formalization

The half-angle integral makes both boundary terms vanish in each descent. Dimension seven detects a reversal of the operators. Apply $`m=3`$ to 1 and then $`m=1`$ to $`1-2u`$, obtaining $`1-8u(1-u)`$. Reversing the order would incorrectly give $`1-16u(1-u)/3`$. The regression test checks both the order in the integral identity and the resulting polynomial.

A trial wall only needs finite regularity. Requiring an analytic boundary at that stage could assume the desired conclusion. The proof first uses flux to remove the last scalar. An exact rotation identity on the same physical domain and local uniqueness of the implicit solution then give an analytic orbit for the inner wall.

## Where the physical field enters

An implication from a suitable family of fields is useful only after the fields have been constructed. Three files locate the relevant step. [ArenaPhysical](../bridge/ArenaPhysical.lean) supplies the physical fields and the rotation identity at finite radius. [ArenaFlat](../bridge/ArenaFlat.lean) identifies the limiting field pointwise with the response of the same planar array. [ArenaMatch](../bridge/ArenaMatch.lean) matches their normalization and shape parameters. This discharges the last premise of the [main proof](../bridge/AllDimensions.lean).

A [separate formulation](../lean/check/Neutral.lean) puts the continuous profile directly on the unit sphere and writes the equation with Mathlib’s Laplacian. The statement check and the kernel runs are part of this project. Independent peer review remains valuable.
