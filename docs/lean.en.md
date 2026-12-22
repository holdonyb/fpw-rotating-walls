# How to read the higher-dimensional Lean proof

## 1. Read the question before the construction

The [standalone statement](../lean/check/Neutral.lean) imports only Mathlib. Directions belong to the unit sphere in real Euclidean space. First prescribe $`n\ge3`$, $`k>0`$ and one direction. Then choose two nonempty open sets. Both $`D\subsetneq E`$ and $`\overline D\subsetneq\overline E`$ are required. This excludes a change of boundary convention.

In `obstacle`, the union has compact closure and path-connected exterior. Near each boundary point an analytic function with nonzero differential defines the interior by its negative side and the boundary by its zero set. The components have disjoint closures and are homeomorphic to $`B^2\times S^{n-2}`$. In dimension three these are solid tori. Several components are allowed.

In `soundSoft`, the unknown $`s`$ is the scattered field and $`u=e^{ikd\cdot x}+s`$ is the total field. The equation uses Mathlib’s Laplacian in the exterior. The total field vanishes on the boundary. Radiation holds uniformly on the sphere, with radial derivative $`Ds(re)[e]`$. The far field is a continuous complex function on that sphere. The two experiments share a single pair $`s,F`$.

## 2. Compare two mathematical statements

The [original contract](../lean/Rotating/Contract.lean) asks for a counterexample at every prescribed incident wave. The name of the [main theorem](../bridge/AllDimensions.lean) is `Rotating.all_dimensions`. The comparison with the standalone statement has several steps.

[Match](../lean/check/Match.lean) uses separation of finitely many closures to transfer defining functions to the boundary of the union. Openness of the exterior upgrades connectedness to path connectedness. The coordinate sum of second derivatives agrees with the Laplacian. A chain rule on all sufficiently large spheres recovers the radial derivative. The uniform $`C/r`$ remainder gives a uniform limit of continuous functions. The resulting theorem `rejected` refutes uniqueness of the obstacle for each prescribed wave.

[Concrete checks](../tests/Examples.lean) take dimension three, $`k=1`$ and the first coordinate direction. They also verify unit amplitude, exclude the empty obstacle and prove uniqueness of the far profile of a fixed scattered field. Two distinct obstacles can produce the same scattered field without violating this last fact.

## 3. Fix the entire apparatus

[SpectralCut](../bridge/SpectralCut.lean) first chooses a common high-frequency cutoff. [SmallDevice](../bridge/SmallDevice.lean) selects a finite array, final planar shape and nonzero normalization in a sufficiently small neighborhood. The dimension is specified after this selection. The radius of revolution may depend on dimension.

[PlanarArray](../bridge/PlanarArray.lean) and [PlanarMatch](../bridge/PlanarMatch.lean) retain feedback from the disk array to the main wall. Differentiation must include the change in effective illumination with the shape. The derivative to invert is that of the entire map at the actual planar zero. [PlanarSlope](../bridge/PlanarSlope.lean) supplies the nonzero slope needed to eliminate the last scalar.

## 4. From a weak solution to an outgoing field

The [energy argument](energy-to-chart.md) uses three separated regions for the inner return, the exterior volume source and the auxiliary disk correction. At the planar parameter a full-disk argument cancels the return. [SiteSolve](../bridge/SiteSolve.lean) solves the fixed perforated-disk problem with analytic dependence on shapes and exterior parameters. Planar uniqueness uses zero flux, decay of circular modes and unique continuation.

The weak solution initially determines a function only almost everywhere. Interior regularity supplies a classical representative on the open set. Mode estimates in boundary collars extend it continuously to the walls. [RimRealization](../lean/RimRealization.lean) and [PhysicalScatter](../lean/PhysicalScatter.lean) identify the cutoff source and the spatial convolution. Near the axis and at infinity the field is given by an actual high-dimensional volume potential. This accounts for both axial regularity and physical radiation.

## 5. Exact width and the shape derivative

The cylinder has length $`2L`$. Mode $`m`$ at the middle requires the entire factor $`e^{L|m|}`$. A bound with $`e^{(L-\epsilon)|m|}`$ would leave a loss in the high-frequency inverse. [SpectralHeight](../bridge/SpectralHeight.lean) treats the two signs of the frequency separately. [SpectralPotential](../bridge/SpectralPotential.lean) realizes $`(1+y/R)^{-2}`$ by inverting a multiplication operator twice. The coefficient uses order five. The terminal data regain order six.

[CurveSmooth](../lean/CurveSmooth.lean) and [ArenaTrace](../bridge/ArenaTrace.lean) use small translations to read terminal derivatives of the physical field. In [ArenaInputs](../bridge/ArenaInputs.lean), `input_limit` gives a bound on one fixed ball of shapes,

```math
\sup_{g\in B(g_*,\delta)}
 \max\{\|F_R(g)-F_\infty(g)\|,\ \|DF_R(g)-DF_\infty(g)\|\}
 \le C R^{-1/2}.
```

The pair `jet` consists of the value and the Fréchet derivative in the shape variable. The disk count and normalization are fixed. Only a uniform estimate on values of the separated kernel is used. Joint analyticity in the fixed-domain problem controls the shape derivative.

## 6. Obtain two exact nodal walls

[ArenaFlat](../bridge/ArenaFlat.lean) identifies the planar limit on a neighborhood of shapes. [ArenaPhysical](../bridge/ArenaPhysical.lean) supplies the corresponding finite-radius data and the angular shift identity. [ArenaMatch](../bridge/ArenaMatch.lean) constructs all the inputs required by `Matched`.

[WallLimit](../lean/WallLimit.lean) solves the projected equation and uses the real-potential flux and nonzero slope to recover the full zero trace. Rotating this solution then preserves the full zero trace. The physical shift identity and local uniqueness of an analytic implicit solution give the inner wall an analytic orbit. The trial shapes need only finite regularity. Finally [PhysicalPair](../lean/PhysicalPair.lean) gives two obstacles at a finite radius. [ScaleWave](../lean/ScaleWave.lean) rotates and rescales them to the prescribed parameters.

The [stronger statement](../supplement/CommonStatement.lean) fixes $`m>0`$ before the dimension and the wave. It uses the same $`P_i`$ in both obstacles. [Shared](../supplement/Shared.lean) reserves one index for the central component, retains every passive index, proves separation of closures and carries this decomposition through revolution. [Labelled](../supplement/Labelled.lean) obtains the two exact walls on this physical branch and changes coordinates on every component together. Positions may vary even though the count is fixed.

## 7. Distinguish the checks

The [acceptance file](../lean/CheckAnswer.lean) checks the exact original type. The [matching proof](../lean/check/Match.lean) checks a different mathematical formulation. The [joint audit](../bridge/CheckPlanar.lean) examines declarations and their axioms in the designated modules. Kernel replay rechecks the proof terms. See the [verification record](verification.md) for commands and evidence. These checks use one Lean toolchain. Independent peer review is a separate matter.
