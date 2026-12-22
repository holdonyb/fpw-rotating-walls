# Claim and scope

## Theorem

Fix $`n\ge3`$, a wavenumber $`k>0`$ and a unit incident direction $`d`$. The two sound-soft obstacles take the form $`B\cup H`$ and $`B\cup O`$ with $`\overline H\subset O`$. Each component has regular real analytic boundary and interior homeomorphic to $`B^2\times S^{n-2}`$. Closures in either configuration are pairwise disjoint. Both exteriors are connected.

For the unit-amplitude plane wave $`e^{ikd\cdot z}`$, the two total fields coincide throughout the larger obstacle’s exterior. The scattered wave satisfies the physical Sommerfeld condition. Hence the complex far fields agree exactly in every observation direction. The exact wall is obtained at a sufficiently large finite parameter before taking the far-field limit. This order keeps both obstacles bounded.

## How to evaluate the claim

The written argument uses finite-apparatus estimates from the planar work. Check the final feedback derivative, separated kernel normalization, radiation at the axis, critical width and inner-wall analyticity. The supplement gives a second proof of a three-dimensional estimate. The review identifies concrete tests that could invalidate the argument.

The [unconditional Lean theorem](../bridge/AllDimensions.lean) gives two nonempty strictly nested bounded open obstacles with strictly nested closures, a common scattered field and a common far field. The [stronger theorem](../supplement/Labelled.lean) identifies all the common components. Their count $`m>0`$ can be fixed before the dimension and the illumination. Each configuration has $`m+1`$ components. A [Mathlib-only statement](../lean/check/Neutral.lean) uses continuous far fields on the unit sphere. The [matching proof](../lean/check/Match.lean) refutes obstacle uniqueness for each prescribed incident wave.

## Limits of the claim

The common set $`B`$ contains passive components. In dimension three the main component itself has a through-hole. Removing the common components may change the effective illumination. Filling the hole changes the domain and the boundary conditions. A single connected obstacle, all components of ball type, or a pair that works for several illuminations would each require a separate argument.
