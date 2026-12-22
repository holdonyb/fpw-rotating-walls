import TracePull
import RellichCircle
import CircleBalance
import Mollify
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
  let extra : Array Name := #[`LineTest, `RotationTest, `WidthTest, `PDETest, `LocalIntegral, `Packet, `AreaTest, `RingMass, `RingLimit, `FluxTest, `GreenLocal, `WeakGreen, `InverseTest, `SpliceTest, `EndProduct, `EndAlgebra, `EndRaise, `EndTower, `EndLimit, `Checked, `LineID, `LineLimits, `LineODE, `LineRadiation, `LineProof, `RingOperator, `ShellTransfer, `ShellPair, `ShellGeometry, `ShellSolve, `WeakInverse, `WeakCut, `WeakSolve, `PhysicalLimit, `FeedbackLip, `FeedbackSelect, `FeedbackArray, `CutProduct, `CutLocal, `CutField, `NormLap, `AxisLap, `AxisSource, `Research, `AxisSymmetry, `AxisRead, `ScaleLap, `ScaleFar, `ScaleGeometry, `ScaleWave, `AxisField, `VolumeSplit, `HalfPolar, `AngleExact, `FiberKernel, `VolumeReturn, `FiberBounds, `MeridianReturn, `CompactShell, `AvoidRadius, `ZeroExterior, `ZeroCritical, `CircleTrace, `ClassicalColumn, `MiddleField, `PhysicalWall, `EnergyFreq, `EnergyLow, `EnergyTotal, `EnergySpace, `EnergyMass, `EnergyBand, `EnergyCritical, `EnergyShift, `EnergyReturn, `DiskInverse, `DiskObservation, `ShellCovariance, `PullMetric, `EnergyForm, `EnergyPull, `EnergyAction, `EnergyIntegral, `EnergyPositive, `EnergyDeform, `IncidentPower, `IncidentCut, `IncidentJet, `IncidentFamily, `IncidentCritical, `Regression, `WallBranch, `WallImmersion, `WallLimit, `Revolution, `Assemble, `LocalPair, `TurnColumn, `PhysicalPair, `Complement, `AnalyticBoundary, `DiskProfile, `TurnLimit, `TurnEnergy, `TraceReader, `TraceLow, `TracePhysical, `TraceMatch, `TraceSlice, `TracePath, `TracePull, `RellichMode, `RellichCircle, `DiskScale, `EnergyMask, `MaskRegion, `MaskSource, `DiskFree, `MaskMeasure, `ReturnRings, `MaskTest, `PlanarReturn, `RingLayout, `EnergyCurrent, `RingField, `RingCurrent, `RingFlux, `RadialMask, `AnnularParseval, `CircleBalance, `WeakRegular, `Mollify, `AxisSlice, `ShellSource, `AxisMask, `PhysicalSource, `MeridianProblem, `WeakLocal, `WeakProblem, `ReturnCopy, `PhysicalScatter, `UndoWeight, `ChartRealization, `TestTransport, `ChartEnergy, `EnergyApprox, `CompactGraph, `PullAxes, `PullParts, `PullGradient, `PullClosure, `PullMass, `PullTransport, `LiftWave, `LiftGraph, `PullSquare, `InteriorGain, `InteriorCut, `InteriorOrder, `InteriorMoments, `InteriorSmooth, `InteriorPatch, `InteriorWeak, `InteriorFactor, `InteriorEquation, `InteriorReturn, `InteriorAnnulus, `InteriorPhysical, `InteriorSolution, `ChartCoordinates, `TraceGradient, `TraceSolution, `TraceZero, `TraceRim, `ChartCollars, `OpenTrace, `ModeMaximum, `TraceMultiplier, `OpenCylinder, `WallExtension, `RimEquation, `RimIncident, `RimSurface, `RimDescent, `RimState, `RimPhysical, `RimEnergy, `RimRealization, `FlatTransport, `FlatState, `Motion, `MotionWindow, `MotionMatrix, `Stage, `MoveMeasure, `MoveSquare, `MoveEnergy, `MoveForm, `MoveRead, `MoveSolve, `MoveChange, `MoveSource, `MoveCoupling, `MoveJoint, `CurveRead, `CurveChart, `CurveField, `LogMeasure, `LogArea, `LogDensity, `LogCollar, `CurveActual, `CurveSmooth]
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

#check Rotating.eventual_collision
#print axioms Rotating.eventual_collision
#print axioms Rotating.curvature_bound
#print axioms Rotating.rotationHomeo
#check Rotating.separated_rate
#print axioms Rotating.separated_rate
#print axioms Rotating.four_mirror
#print axioms Rotating.sphere_compare
#check Rotating.small_return
#print axioms Rotating.small_return
#print axioms Rotating.finite_feedback

#print axioms Rotating.green_unit_pole
#print axioms Rotating.profile
#print axioms Rotating.green_data
#print axioms Rotating.physical_tail
#print axioms Rotating.outgoing_three
#print axioms Rotating.coupled_family
#print axioms Rotating.mixed_control
#print axioms Rotating.shape_limit
#print axioms Rotating.from_compact_source
#print axioms Rotating.analytic_collision
#print axioms Rotating.coupled_collision
#print axioms Rotating.true_free_inverse
#print axioms Rotating.physical_splice
#print axioms Rotating.weak_green
#print axioms Rotating.EndTrace.tower_coeff
#print axioms Rotating.EndTrace.projected_limit
#print axioms Rotating.Line.green_rate
#print axioms Rotating.operator_rate
#print axioms Rotating.Weak.with_trace
#print axioms Rotating.Weak.shell_family
#print axioms Rotating.Shell.Annuli.critical_limit
#print axioms Rotating.array_nondegenerate
#print axioms Rotating.axis_conjugate
#print axioms Rotating.two_cutoffs
#print axioms Rotating.meridian_splice
#print axioms Rotating.unit_axis_iff
#print axioms Rotating.axis_field
#print axioms Rotating.physical_return
#print axioms Rotating.Weak.avoid_radius
#print axioms Rotating.Weak.correction_compact
#print axioms Rotating.Weak.zero_critical
#print axioms Rotating.Circle.terminal_curve
#print axioms Rotating.Circle.middle_field
#print axioms Rotating.Circle.trial_from_cylinder
#print axioms Rotating.Energy.rellich
#print axioms Rotating.Energy.value_injective
#print axioms Rotating.Energy.shifted
#print axioms Rotating.Energy.energy_critical
#print axioms Rotating.Energy.measured_return
#print axioms Rotating.Energy.disk_inverse
#print axioms Rotating.Energy.disk_observation
#print axioms Rotating.Energy.cancel
#print axioms Rotating.Energy.disk_area
#print axioms Rotating.Energy.incident_critical
#print axioms Rotating.Orbits.immersion
#print axioms Rotating.Orbits.finite_walls
#print axioms Rotating.Solid.body_admissible
#print axioms Rotating.Solid.pair
#print axioms Rotating.Solid.collision_of_charts
#print axioms Rotating.Solid.exterior_disks
#print axioms Rotating.Solid.upgrade
#print axioms Rotating.Solid.disk_of_wall
#print axioms Rotating.Solid.profiles_of_disks
#print axioms Rotating.Energy.turn_energy
#print axioms Rotating.TraceReader.read_eq
#print axioms Rotating.TraceReader.samples
#print axioms Rotating.TraceReader.ordered_trace
#print axioms Rotating.TraceReader.match_chart
#print axioms Rotating.TraceReader.represents
#print axioms Rotating.TraceReader.field_path
#print axioms Rotating.TraceReader.cylinder_path
#print axioms Rotating.TraceReader.Coordinates.physical
#print axioms Rotating.RellichMode.flux_zero
#print axioms Rotating.RellichMode.exterior_zero

#print axioms Rotating.Energy.Meridian.chart_of_energy
#print axioms Rotating.Energy.Meridian.physical_scatter
#print axioms Rotating.Energy.Meridian.from_weak
#print axioms Rotating.Energy.ReturnRings.planar
#print axioms Rotating.Energy.Regular.converge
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
#print axioms Rotating.Energy.Meridian.physical_state
#print axioms Rotating.Energy.Meridian.State.covers
#print axioms Rotating.Energy.Coordinates.state_from_energy
#print axioms Rotating.Energy.Meridian.realizes_of_state
#print axioms Rotating.Energy.Coordinates.flat_transport
#print axioms Rotating.Energy.Coordinates.flat_from_energy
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
#print axioms Rotating.TraceReader.LogMap.comparison
#print axioms Rotating.TraceReader.LogMap.coords_preserve
#print axioms Rotating.TraceReader.LogMap.spir_real
#print axioms Rotating.TraceReader.LogMap.coord_map
#print axioms Rotating.TraceReader.LogMap.det_min
#print axioms Rotating.TraceReader.LogMap.injective
#print axioms Rotating.TraceReader.LogMap.push
#print axioms Rotating.TraceReader.LogMap.collar
#print axioms Rotating.Energy.Meridian.State.scaled
#print axioms Rotating.Energy.Meridian.State.measured
#print axioms Rotating.Energy.Meridian.State.smooth_total
#print axioms Rotating.Energy.Meridian.translated_end
