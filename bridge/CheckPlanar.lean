import PlanarField
import TracePull
import PlanarUnique
import SolvedFamily
import FlatIdentify
import ShapeCut
import SiteCopy
import WarpIdentify
import AllDimensions
import SmallDevice
import ChartCollars
import FlatState
import CurveField
import LogCollar
import CurveSmooth

open Lean Elab Command
#check Rotating.collision_of_trials
#print axioms Rotating.collision_of_trials
#print axioms Rotating.angular_weight_derivative
#print axioms Rotating.analytic_orbit
#print axioms Rotating.glued

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra : Array Name := #[`LineTest, `RotationTest, `WidthTest, `PDETest, `LocalIntegral, `Packet, `AreaTest, `RingMass, `RingLimit, `FluxTest, `GreenLocal, `WeakGreen, `InverseTest, `SpliceTest, `EndProduct, `EndAlgebra, `EndRaise, `EndTower, `EndLimit, `Checked, `LineID, `LineLimits, `LineODE, `LineRadiation, `LineProof, `RingOperator, `ShellTransfer, `ShellPair, `ShellGeometry, `ShellSolve, `WeakInverse, `WeakCut, `WeakSolve, `PhysicalLimit, `FeedbackLip, `FeedbackSelect, `FeedbackArray, `CutProduct, `CutLocal, `CutField, `NormLap, `AxisLap, `AxisSource, `Research, `AxisSymmetry, `AxisRead, `ScaleLap, `ScaleFar, `ScaleGeometry, `ScaleWave, `AxisField, `VolumeSplit, `HalfPolar, `AngleExact, `FiberKernel, `VolumeReturn, `FiberBounds, `MeridianReturn, `CompactShell, `AvoidRadius, `ZeroExterior, `ZeroCritical, `CircleTrace, `ClassicalColumn, `MiddleField, `PhysicalWall, `EnergyFreq, `EnergyLow, `EnergyTotal, `EnergySpace, `EnergyMass, `EnergyBand, `EnergyCritical, `EnergyShift, `EnergyReturn, `DiskInverse, `DiskObservation, `ShellCovariance, `PullMetric, `EnergyForm, `EnergyPull, `EnergyAction, `EnergyIntegral, `EnergyPositive, `EnergyDeform, `IncidentPower, `IncidentCut, `IncidentJet, `IncidentFamily, `IncidentCritical, `Regression, `WallBranch, `WallImmersion, `WallLimit, `Revolution, `Assemble, `LocalPair, `TurnColumn, `PhysicalPair, `Complement, `AnalyticBoundary, `DiskProfile, `TurnLimit, `TurnEnergy, `TraceReader, `TraceLow, `TracePhysical, `TraceMatch, `TraceSlice, `TracePath, `TracePull, `RellichMode, `RellichCircle, `DiskScale, `EnergyMask, `MaskRegion, `MaskSource, `DiskFree, `MaskMeasure, `ReturnRings, `MaskTest, `PlanarReturn, `RingLayout, `EnergyCurrent, `RingField, `RingCurrent, `RingFlux, `RadialMask, `AnnularParseval, `CircleBalance, `WeakRegular, `Mollify, `AxisSlice, `ShellSource, `AxisMask, `PhysicalSource, `MeridianProblem, `WeakLocal, `WeakProblem, `ReturnCopy, `PhysicalScatter, `UndoWeight, `ChartRealization, `TestTransport, `ChartEnergy, `EnergyApprox, `CompactGraph, `PullAxes, `PullParts, `PullGradient, `PullClosure, `PullMass, `PullTransport, `LiftWave, `LiftGraph, `PullSquare, `InteriorGain, `InteriorCut, `InteriorOrder, `InteriorMoments, `InteriorSmooth, `InteriorPatch, `InteriorWeak, `InteriorFactor, `InteriorEquation, `InteriorReturn, `InteriorAnnulus, `InteriorPhysical, `InteriorSolution, `ChartCoordinates, `TraceGradient, `TraceSolution, `TraceZero, `TraceRim, `ChartCollars, `OpenTrace, `ModeMaximum, `TraceMultiplier, `OpenCylinder, `WallExtension, `RimEquation, `RimIncident, `RimSurface, `RimDescent, `RimState, `RimPhysical, `RimEnergy, `RimRealization, `FlatTransport, `FlatState, `Motion, `MotionWindow, `MotionMatrix, `Stage, `MoveMeasure, `MoveSquare, `MoveEnergy, `MoveForm, `MoveRead, `MoveSolve, `MoveChange, `MoveSource, `MoveCoupling, `MoveJoint, `CurveRead, `CurveChart, `CurveField, `LogMeasure, `LogArea, `LogDensity, `LogCollar, `CurveActual, `CurveSmooth, `PlanarArray, `PlanarLift, `PlanarSlope, `PlanarMatch, `PlanarField, `PlanarUnique, `PlaneTransfer, `OuterZero, `WeakContinue, `WeakUnique, `SolvedFamily, `FlatUnique, `FlatCompare, `FlatPaste, `FlatOuter, `FlatIdentify, `SmallDevice, `ShapeJet, `ShapeLog, `ShapeReflection, `ShapeBand, `ShapeCut, `ShapeBody, `ShapeAct, `ShapeHome, `ShapeCoeff, `ShapeSite, `SitePhysical, `SiteFlat, `SiteSolve, `SiteChange, `SiteForm, `SiteCompare, `SiteFields, `SiteCopy, `WarpSurface, `WarpPoints, `WarpLayout, `WarpClear, `WarpInstall, `WarpTube, `WarpCover, `WarpAgree, `WarpBodies, `WarpProfile, `WarpProfiles, `WarpRealizes, `WarpIdentify, `SpectralRead, `SpectralMean, `SpectralHeight, `SpectralShape, `SpectralPotential, `SpectralEnd, `SpectralCut, `ArenaInputs, `ArenaLive, `ArenaTrace, `ArenaChart, `ArenaSpin, `ArenaPhysical, `ArenaFlat, `ArenaMatch, `AllDimensions]
  let mut modules := 0
  let mut thms := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless extra.contains m || m.getRoot == `Exterior || m.getRoot == `Rotating || m.getRoot == `FPW do continue
    modules := modules + 1
    logInfo m!"MODULE {m}"
    for c in data.constants do
      if c.isAxiom || c.isUnsafe then throwError "rejected {c.name}"
      if c.isTheorem then thms := thms + 1
      for a in (← collectAxioms c.name) do
        unless allowed.contains a do throwError "unexpected {a} for {c.name}"
  if modules == 0 || thms == 0 then throwError "empty audit"
  logInfo m!"CHECKED modules={modules} theorem_declarations={thms}"

#print axioms FPW.CenterParameters.actual_centers
#print axioms Rotating.PlanarLift.Device.exists_transverse
#print axioms Rotating.PlanarLift.Device.common_device
#print axioms Rotating.PlanarLift.Device.conditional_answer

#print axioms Rotating.PlanarLift.Device.physical_device
#print axioms Rotating.TraceReader.represents
#print axioms Rotating.TraceReader.field_path
#print axioms Rotating.TraceReader.cylinder_path
#print axioms Rotating.TraceReader.Coordinates.physical
#print axioms Rotating.RellichMode.flux_zero
#print axioms Rotating.RellichMode.exterior_zero
#print axioms FPW.PlanarUnique.continuation
#print axioms FPW.PlanarUnique.outgoing_unique

#print axioms Rotating.Energy.Meridian.chart_of_energy
#print axioms Rotating.Energy.Meridian.physical_scatter
#print axioms Rotating.Energy.Meridian.from_weak
#print axioms Rotating.Energy.ReturnRings.planar
#print axioms Rotating.Energy.Regular.converge
#print axioms Rotating.Energy.ReturnRings.unique
#print axioms Rotating.Energy.ReturnRings.install
#print axioms Rotating.Energy.ReturnRings.solved_family
#print axioms Rotating.Energy.Regular.weak_continue
#print axioms Rotating.Energy.Coordinates.test_transport
#print axioms Rotating.Energy.Coordinates.lift_graph
#print axioms Rotating.Energy.Interior.meridian_regular
#print axioms Rotating.Energy.Interior.transport_continuous
#print axioms Rotating.Energy.Interior.smooth_from_return
#print axioms Rotating.Energy.Coordinates.interior_from_energy
#print axioms Rotating.Energy.Coordinates.chart_of_coordinates
#print axioms Rotating.Energy.Coordinates.gradient_on
#print axioms Rotating.TraceReader.Coordinates.physical_total
#print axioms Rotating.TraceReader.Coordinates.initial_zero
#print axioms Rotating.TraceReader.Coordinates.sound_soft
#print axioms Rotating.Energy.Coordinates.chart_of_collars
#print axioms Rotating.TraceReader.Coordinates.curve_modes
#print axioms Rotating.Circle.ode_bound
#print axioms Rotating.TraceReader.product_bound
#print axioms Rotating.Circle.OpenCylinder.decay
#print axioms Rotating.TraceReader.Coordinates.continuous_edge
#print axioms Rotating.Energy.Interior.Tested.homogeneous
#print axioms Rotating.Energy.Meridian.total_eq
#print axioms Rotating.Energy.Meridian.Surface.openCylinder
#print axioms Rotating.Circle.descend
#print axioms Rotating.Energy.Meridian.State.cylinder
#print axioms Rotating.Energy.Meridian.State.boundary
#print axioms Rotating.Energy.PlaneTransfer.dirichlet
#print axioms Rotating.Energy.PlaneTransfer.compare
#print axioms Rotating.Energy.PlaneTransfer.local_compare
#print axioms Rotating.Energy.ReturnRings.match_gap
#print axioms Rotating.Energy.PlaneTransfer.identify
#print axioms Rotating.Energy.Meridian.physical_state
#print axioms Rotating.Energy.Meridian.State.covers
#print axioms Rotating.Energy.Coordinates.state_from_energy
#print axioms Rotating.Energy.Meridian.realizes_of_state
#print axioms Rotating.Energy.Coordinates.flat_transport
#print axioms Rotating.Energy.Coordinates.flat_from_energy
#print axioms Rotating.PlanarLift.Device.small_device
#print axioms Rotating.Shape.J_deriv
#print axioms Rotating.Shape.Q_deriv
#print axioms Rotating.Shape.extension_smooth
#print axioms Rotating.Shape.seam
#print axioms Rotating.Shape.open_wide
#print axioms Rotating.Shape.response_smooth
#print axioms Rotating.Shape.shift_point
#print axioms Rotating.Energy.Motion.family
#print axioms Rotating.Energy.Motion.clamp_norm
#print axioms Rotating.Energy.Motion.observe_apply
#print axioms Rotating.Energy.Motion.Frame.coord
#print axioms Rotating.Energy.Motion.Frame.aligned
#print axioms Rotating.Energy.Motion.Frame.interior
#print axioms Rotating.Energy.Stage.disjoint
#print axioms Rotating.Energy.Stage.ann_zero
#print axioms Rotating.Energy.Stage.flat
#print axioms Rotating.Energy.Coordinates.ProperMove.density
#print axioms Rotating.Energy.Coordinates.ProperMove.coeff
#print axioms Rotating.Energy.Coordinates.ProperMove.pull_exists
#print axioms Rotating.Energy.Coordinates.ProperMove.slope
#print axioms Rotating.Energy.Coordinates.ProperMove.transport_value
#print axioms Rotating.Energy.Coordinates.ProperMove.onto
#print axioms Rotating.Energy.Coordinates.ProperMove.pull_test
#print axioms Rotating.Energy.Coordinates.Same.out
#print axioms Rotating.Energy.Coordinates.Same.load
#print axioms Rotating.Energy.Coordinates.down_null
#print axioms Rotating.Weak.joint_solution
#print axioms Rotating.Energy.Coordinates.Change.energy_eq
#print axioms Rotating.Energy.Coordinates.Change.compare
#print axioms Rotating.Energy.Coordinates.Same.auxiliary
#print axioms Rotating.Energy.Coordinates.Same.first_load
#print axioms Rotating.Energy.Coordinates.Change.carry
#print axioms Rotating.Energy.Coordinates.Change.output
#print axioms Rotating.Weak.chart_solution
#print axioms Rotating.TraceReader.Coordinates.terminal_eq
#print axioms Rotating.TraceReader.Coordinates.low_eq
#print axioms Rotating.TraceReader.from_values
#print axioms Rotating.TraceReader.Coordinates.end_read
#print axioms Rotating.TraceReader.Coordinates.low_read
#print axioms Rotating.Energy.Meridian.State.terminal
#print axioms Rotating.Energy.Meridian.State.low
#print axioms Rotating.Shape.map_diff
#print axioms Rotating.Shape.map_compact
#print axioms Rotating.Shape.adjust_analytic
#print axioms Rotating.Shape.act_spin
#print axioms Rotating.Shape.good_small
#print axioms Rotating.Shape.Good.rel
#print axioms Rotating.Shape.Good.change_diff
#print axioms Rotating.Shape.Setup.regular
#print axioms Rotating.Shape.Setup.aligned
#print axioms Rotating.Shape.Setup.actual
#print axioms Rotating.Shape.Site.inside
#print axioms Rotating.Shape.Site.side
#print axioms Rotating.Shape.Site.quiet
#print axioms Rotating.Shape.Site.fit
#print axioms Rotating.Shape.Site.physical
#print axioms Rotating.Shape.Site.match_gap
#print axioms Rotating.Shape.Site.flat
#print axioms Rotating.Shape.Site.build
#print axioms Rotating.Shape.Site.chart
#print axioms Rotating.Shape.Site.y_all
#print axioms Rotating.Shape.Site.lift_fixed
#print axioms Rotating.Shape.Site.invariant
#print axioms Rotating.Shape.Site.Family.live
#print axioms Rotating.Shape.Site.Family.equal
#print axioms Rotating.Shape.Site.Family.actual_field
#print axioms Rotating.Shape.Site.Family.limit_field
#print axioms Rotating.Shape.Site.Family.state_copy
#print axioms Rotating.TraceReader.LogMap.comparison
#print axioms Rotating.TraceReader.LogMap.coords_preserve
#print axioms Rotating.TraceReader.LogMap.spir_real
#print axioms Rotating.TraceReader.LogMap.coord_map
#print axioms Rotating.TraceReader.LogMap.det_min
#print axioms Rotating.TraceReader.LogMap.injective
#print axioms Rotating.TraceReader.LogMap.push
#print axioms Rotating.TraceReader.LogMap.collar
#print axioms Rotating.Shape.warp
#print axioms Rotating.Shape.E_sq
#print axioms Rotating.Shape.ring_point
#print axioms Rotating.Shape.home_shift
#print axioms Rotating.Shape.home_end
#print axioms Rotating.Shape.Layout.disk_sep
#print axioms Rotating.Shape.Layout.holes_eq
#print axioms Rotating.Shape.Layout.ray_clear
#print axioms Rotating.Shape.Layout.shield
#print axioms Rotating.Shape.Layout.site
#print axioms Rotating.Shape.Layout.normal_diff
#print axioms Rotating.Shape.Layout.tube
#print axioms Rotating.Shape.Layout.col_into
#print axioms Rotating.Shape.Layout.cover_panel
#print axioms Rotating.Shape.place_marked
#print axioms Rotating.Shape.place_spin
#print axioms Rotating.Shape.place_slide
#print axioms Rotating.Shape.Layout.shared
#print axioms Rotating.Shape.Layout.holes_spin
#print axioms Rotating.Shape.Layout.holes_slide
#print axioms Rotating.Shape.Layout.strict
#print axioms Rotating.Shape.Layout.micro_smooth
#print axioms Rotating.Shape.Layout.both_profiles
#print axioms Rotating.Shape.Layout.prof_above
#print axioms Rotating.Shape.Layout.prof_strict
#print axioms Rotating.Shape.Layout.realizes
#print axioms Rotating.Shape.Layout.flat_values
#print axioms Rotating.Energy.Meridian.State.scaled
#print axioms Rotating.Energy.Meridian.State.measured
#print axioms Rotating.Energy.Meridian.State.smooth_total
#print axioms Rotating.Energy.Meridian.translated_end
#print axioms Rotating.Shape.Spectral.comp_value
#print axioms Rotating.Shape.Spectral.comp_analytic
#print axioms Rotating.Shape.Spectral.value_mul
#print axioms Rotating.Shape.Spectral.mean_value
#print axioms Rotating.Shape.Spectral.cont_value
#print axioms Rotating.Shape.Spectral.shaped_value
#print axioms Rotating.Shape.Spectral.planar_value
#print axioms Rotating.Shape.Spectral.tangent_value
#print axioms Rotating.Shape.Spectral.height_value
#print axioms Rotating.Shape.Spectral.tangent_an
#print axioms Rotating.Shape.Spectral.height_an
#print axioms Rotating.Shape.Spectral.corrected_an
#print axioms Rotating.Shape.Spectral.corrected_value
#print axioms Rotating.Shape.Spectral.directions_an
#print axioms Rotating.Shape.Spectral.directions_eq
#print axioms Rotating.Shape.Spectral.end_deriv
#print axioms Rotating.Shape.Spectral.cutoff
#print axioms Rotating.Shape.Spectral.Radius.near
#print axioms Rotating.Shape.Spectral.Ready.mean
#print axioms Rotating.Shape.Arena.input_limit
#print axioms Rotating.Shape.Arena.energy_an
#print axioms Rotating.Shape.Arena.live
#print axioms Rotating.Shape.Arena.Live.sliding
#print axioms Rotating.Shape.Arena.Live.last_modes
#print axioms Rotating.Shape.Arena.Live.chart
#print axioms Rotating.Shape.Arena.rotate_chart
#print axioms Rotating.Shape.Arena.spun_near
#print axioms Rotating.Shape.Arena.physical_charts
#print axioms Rotating.Shape.Arena.planar_chart
#print axioms Rotating.Shape.matched
#print axioms Rotating.all_dimensions
#print axioms Rotating.refute_unique
