# Lean modules · 模块索引

Only local imports are listed. The table describes the source graph. See the [verification guide](../lean/README.md) for the scope of kernel checks.

仅列本地依赖。核验范围见[中文说明](../lean/README.zh.md)。

| Module · 模块 | Direct imports · 直接导入 |
| --- | --- |
| [Rotating.AngularLimit](../lean/Rotating/AngularLimit.lean) | [Rotating.Descent](../lean/Rotating/Descent.lean) |
| [Rotating.Block](../lean/Rotating/Block.lean) | — |
| [Rotating.Continuation](../lean/Rotating/Continuation.lean) | — |
| [Rotating.Contract](../lean/Rotating/Contract.lean) | — |
| [Rotating.Critical](../lean/Rotating/Critical.lean) | [Rotating.Reduction](../lean/Rotating/Reduction.lean) |
| [Rotating.Descent](../lean/Rotating/Descent.lean) | [Rotating.Kernel](../lean/Rotating/Kernel.lean) |
| [Rotating.Factor](../lean/Rotating/Factor.lean) | [Rotating.RadialKernel](../lean/Rotating/RadialKernel.lean) |
| [Rotating.Four](../lean/Rotating/Four.lean) | [Rotating.AngularLimit](../lean/Rotating/AngularLimit.lean) |
| [Rotating.Geometry](../lean/Rotating/Geometry.lean) | — |
| [Rotating.Glue](../lean/Rotating/Glue.lean) | [Rotating.Block](../lean/Rotating/Block.lean) |
| [Rotating.Kernel](../lean/Rotating/Kernel.lean) | — |
| [Rotating.Limit](../lean/Rotating/Limit.lean) | [Rotating.Critical](../lean/Rotating/Critical.lean) |
| [Rotating.Meridian](../lean/Rotating/Meridian.lean) | — |
| [Rotating.Orbit](../lean/Rotating/Orbit.lean) | — |
| [Rotating.Oscillation](../lean/Rotating/Oscillation.lean) | [Rotating.Factor](../lean/Rotating/Factor.lean) |
| [Rotating.Planar](../lean/Rotating/Planar.lean) | [Rotating.Glue](../lean/Rotating/Glue.lean) |
| [Rotating.Potential](../lean/Rotating/Potential.lean) | [FPW.StripInverse](../lean/FPW/StripInverse.lean) |
| [Rotating.RadialKernel](../lean/Rotating/RadialKernel.lean) | [Rotating.Four](../lean/Rotating/Four.lean) |
| [Rotating.Rate](../lean/Rotating/Rate.lean) | [Rotating.Spherical](../lean/Rotating/Spherical.lean), [Rotating.Tail](../lean/Rotating/Tail.lean) |
| [Rotating.Reduction](../lean/Rotating/Reduction.lean) | [Rotating.Strip](../lean/Rotating/Strip.lean), [Rotating.Contract](../lean/Rotating/Contract.lean) |
| [Rotating.Return](../lean/Rotating/Return.lean) | [Rotating.Planar](../lean/Rotating/Planar.lean), [FPW.ImplicitWall](../lean/FPW/ImplicitWall.lean) |
| [Rotating.Spherical](../lean/Rotating/Spherical.lean) | [Rotating.Split](../lean/Rotating/Split.lean) |
| [Rotating.Split](../lean/Rotating/Split.lean) | [Rotating.Oscillation](../lean/Rotating/Oscillation.lean) |
| [Rotating.Strip](../lean/Rotating/Strip.lean) | [FPW.WallFlux](../lean/FPW/WallFlux.lean), [Rotating.Continuation](../lean/Rotating/Continuation.lean) |
| [Rotating.Tail](../lean/Rotating/Tail.lean) | [Rotating.RadialKernel](../lean/Rotating/RadialKernel.lean) |
| [FPW.ArrayCoupling](../lean/FPW/ArrayCoupling.lean) | [FPW.ArrayInput](../lean/FPW/ArrayInput.lean), [FPW.HankelOrders](../lean/FPW/HankelOrders.lean) |
| [FPW.ArrayInput](../lean/FPW/ArrayInput.lean) | [FPW.RegularEncoding](../lean/FPW/RegularEncoding.lean), [FPW.FocusWall](../lean/FPW/FocusWall.lean) |
| [FPW.BesselAsymptotic](../lean/FPW/BesselAsymptotic.lean) | [FPW.BesselOrders](../lean/FPW/BesselOrders.lean) |
| [FPW.BesselFirst](../lean/FPW/BesselFirst.lean) | [FPW.BesselAsymptotic](../lean/FPW/BesselAsymptotic.lean), [FPW.BesselZeros](../lean/FPW/BesselZeros.lean) |
| [FPW.BesselJ](../lean/FPW/BesselJ.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.BesselJacobi](../lean/FPW/BesselJacobi.lean) | [FPW.BesselOrders](../lean/FPW/BesselOrders.lean), [FPW.BesselRegular](../lean/FPW/BesselRegular.lean) |
| [FPW.BesselOrders](../lean/FPW/BesselOrders.lean) | [FPW.BesselJ](../lean/FPW/BesselJ.lean) |
| [FPW.BesselRegular](../lean/FPW/BesselRegular.lean) | [FPW.BesselWave](../lean/FPW/BesselWave.lean) |
| [FPW.BesselWave](../lean/FPW/BesselWave.lean) | [FPW.BesselJ](../lean/FPW/BesselJ.lean), [FPW.Oscillation](../lean/FPW/Oscillation.lean), [FPW.PlaneWave](../lean/FPW/PlaneWave.lean) |
| [FPW.BesselZeros](../lean/FPW/BesselZeros.lean) | [FPW.BesselJ](../lean/FPW/BesselJ.lean) |
| [FPW.BoundarySampling](../lean/FPW/BoundarySampling.lean) | [FPW.HankelArrayBasic](../lean/FPW/HankelArrayBasic.lean), [FPW.CrossDisk](../lean/FPW/CrossDisk.lean) |
| [FPW.CenterArray](../lean/FPW/CenterArray.lean) | [FPW.CenterReturn](../lean/FPW/CenterReturn.lean), [FPW.ArrayInput](../lean/FPW/ArrayInput.lean), [FPW.IncidentWallBasis](../lean/FPW/IncidentWallBasis.lean) |
| [FPW.CenterCoupling](../lean/FPW/CenterCoupling.lean) | [FPW.ArrayCoupling](../lean/FPW/ArrayCoupling.lean), [FPW.CenterArray](../lean/FPW/CenterArray.lean) |
| [FPW.CenterCovariance](../lean/FPW/CenterCovariance.lean) | [FPW.CenterRotation](../lean/FPW/CenterRotation.lean), [FPW.ArrayCoupling](../lean/FPW/ArrayCoupling.lean), [FPW.WallProblemPhi](../lean/FPW/WallProblemPhi.lean) |
| [FPW.CenterEndpoint](../lean/FPW/CenterEndpoint.lean) | [FPW.WallEndpointMerge](../lean/FPW/WallEndpointMerge.lean), [FPW.CenterParameters](../lean/FPW/CenterParameters.lean), [FPW.WallProblemBase](../lean/FPW/WallProblemBase.lean), [FPW.IncidentEndpoint](../lean/FPW/IncidentEndpoint.lean), [FPW.RemoteWall](../lean/FPW/RemoteWall.lean), [FPW.IncidentSlope](../lean/FPW/IncidentSlope.lean) |
| [FPW.CenterParameters](../lean/FPW/CenterParameters.lean) | [FPW.HankelOrders](../lean/FPW/HankelOrders.lean), [FPW.WarpPullback](../lean/FPW/WarpPullback.lean), [FPW.DeformedRadiator](../lean/FPW/DeformedRadiator.lean), [FPW.CenterArray](../lean/FPW/CenterArray.lean) |
| [FPW.CenterReturn](../lean/FPW/CenterReturn.lean) | [FPW.CenterSampling](../lean/FPW/CenterSampling.lean), [FPW.FeedbackAssembly](../lean/FPW/FeedbackAssembly.lean), [FPW.Geometry](../lean/FPW/Geometry.lean) |
| [FPW.CenterRotation](../lean/FPW/CenterRotation.lean) | [FPW.DeformedRadiator](../lean/FPW/DeformedRadiator.lean), [FPW.WallDiagonal](../lean/FPW/WallDiagonal.lean), [FPW.RegularWave](../lean/FPW/RegularWave.lean) |
| [FPW.CenterSampling](../lean/FPW/CenterSampling.lean) | [FPW.BoundarySampling](../lean/FPW/BoundarySampling.lean) |
| [FPW.CenterSolveRotation](../lean/FPW/CenterSolveRotation.lean) | [FPW.CenterCovariance](../lean/FPW/CenterCovariance.lean), [FPW.WallSolve](../lean/FPW/WallSolve.lean), [FPW.IncomingTrace](../lean/FPW/IncomingTrace.lean) |
| [FPW.CircleSelf](../lean/FPW/CircleSelf.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean), [FPW.LogCircle](../lean/FPW/LogCircle.lean), [FPW.Hankel](../lean/FPW/Hankel.lean), [FPW.HankelRadiator](../lean/FPW/HankelRadiator.lean), [FPW.LayerInverse](../lean/FPW/LayerInverse.lean), [FPW.RingGeometry](../lean/FPW/RingGeometry.lean) |
| [FPW.Circulant](../lean/FPW/Circulant.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.Contract](../lean/FPW/Contract.lean) | [FPW.PlaneWave](../lean/FPW/PlaneWave.lean), [FPW.FarField](../lean/FPW/FarField.lean), [FPW.JordanCircle](../lean/FPW/JordanCircle.lean) |
| [FPW.Counterexample](../lean/FPW/Counterexample.lean) | [FPW.CenterSolveRotation](../lean/FPW/CenterSolveRotation.lean), [FPW.WallProblemCenter](../lean/FPW/WallProblemCenter.lean), [FPW.WallDirections](../lean/FPW/WallDirections.lean) |
| [FPW.CoupledSelection](../lean/FPW/CoupledSelection.lean) | [FPW.FeedbackAssembly](../lean/FPW/FeedbackAssembly.lean), [FPW.ImplicitWall](../lean/FPW/ImplicitWall.lean) |
| [FPW.CrossDisk](../lean/FPW/CrossDisk.lean) | [FPW.CircleSelf](../lean/FPW/CircleSelf.lean), [FPW.HankelPhysical](../lean/FPW/HankelPhysical.lean) |
| [FPW.DeformedRadiator](../lean/FPW/DeformedRadiator.lean) | [FPW.CenterReturn](../lean/FPW/CenterReturn.lean), [FPW.ShapeGeometry](../lean/FPW/ShapeGeometry.lean), [FPW.IncidentWallBasis](../lean/FPW/IncidentWallBasis.lean) |
| [FPW.Difference](../lean/FPW/Difference.lean) | [FPW.Radiation](../lean/FPW/Radiation.lean) |
| [FPW.ExteriorConnected](../lean/FPW/ExteriorConnected.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean), [FPW.Contract](../lean/FPW/Contract.lean), [FPW.RingGeometry](../lean/FPW/RingGeometry.lean) |
| [FPW.FarField](../lean/FPW/FarField.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.Feedback](../lean/FPW/Feedback.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.FeedbackAssembly](../lean/FPW/FeedbackAssembly.lean) | [FPW.Feedback](../lean/FPW/Feedback.lean) |
| [FPW.FluxCut](../lean/FPW/FluxCut.lean) | [FPW.Radiation](../lean/FPW/Radiation.lean) |
| [FPW.FluxEnergy](../lean/FPW/FluxEnergy.lean) | [FPW.FluxCut](../lean/FPW/FluxCut.lean), [FPW.FluxTest](../lean/FPW/FluxTest.lean), [FPW.FluxWeak](../lean/FPW/FluxWeak.lean) |
| [FPW.FluxLimit](../lean/FPW/FluxLimit.lean) | [FPW.FluxEnergy](../lean/FPW/FluxEnergy.lean) |
| [FPW.FluxTest](../lean/FPW/FluxTest.lean) | [FPW.FluxCut](../lean/FPW/FluxCut.lean) |
| [FPW.FluxWeak](../lean/FPW/FluxWeak.lean) | [FPW.Radiation](../lean/FPW/Radiation.lean) |
| [FPW.Focus](../lean/FPW/Focus.lean) | [FPW.RingGeometry](../lean/FPW/RingGeometry.lean), [FPW.Oscillation](../lean/FPW/Oscillation.lean), [FPW.PlaneWave](../lean/FPW/PlaneWave.lean) |
| [FPW.FocusArray](../lean/FPW/FocusArray.lean) | [FPW.FocusRadiator](../lean/FPW/FocusRadiator.lean), [FPW.HankelArrayInverse](../lean/FPW/HankelArrayInverse.lean) |
| [FPW.FocusBackground](../lean/FPW/FocusBackground.lean) | [FPW.FocusArray](../lean/FPW/FocusArray.lean), [FPW.HankelArrayPlane](../lean/FPW/HankelArrayPlane.lean) |
| [FPW.FocusRadiator](../lean/FPW/FocusRadiator.lean) | [FPW.FocusResponse](../lean/FPW/FocusResponse.lean), [FPW.CenterSampling](../lean/FPW/CenterSampling.lean), [FPW.Geometry](../lean/FPW/Geometry.lean) |
| [FPW.FocusResponse](../lean/FPW/FocusResponse.lean) | [FPW.FocusScattering](../lean/FPW/FocusScattering.lean), [FPW.HankelArrayBasic](../lean/FPW/HankelArrayBasic.lean) |
| [FPW.FocusScattering](../lean/FPW/FocusScattering.lean) | [FPW.FocusSums](../lean/FPW/FocusSums.lean), [FPW.HankelRadiator](../lean/FPW/HankelRadiator.lean), [FPW.RingPhysical](../lean/FPW/RingPhysical.lean), [FPW.CircleSelf](../lean/FPW/CircleSelf.lean) |
| [FPW.FocusSums](../lean/FPW/FocusSums.lean) | [FPW.Focus](../lean/FPW/Focus.lean), [FPW.BesselWave](../lean/FPW/BesselWave.lean) |
| [FPW.FocusWall](../lean/FPW/FocusWall.lean) | [FPW.FocusBackground](../lean/FPW/FocusBackground.lean), [FPW.HankelArrayTrace](../lean/FPW/HankelArrayTrace.lean) |
| [FPW.Geometry](../lean/FPW/Geometry.lean) | [FPW.ExteriorConnected](../lean/FPW/ExteriorConnected.lean), [FPW.Scaling](../lean/FPW/Scaling.lean) |
| [FPW.GrafCircle](../lean/FPW/GrafCircle.lean) | [FPW.HankelOrders](../lean/FPW/HankelOrders.lean), [FPW.HankelRadiator](../lean/FPW/HankelRadiator.lean), [FPW.BesselJacobi](../lean/FPW/BesselJacobi.lean), [FPW.RegularPolar](../lean/FPW/RegularPolar.lean) |
| [FPW.Hankel](../lean/FPW/Hankel.lean) | [FPW.HankelLog](../lean/FPW/HankelLog.lean) |
| [FPW.HankelArrayBasic](../lean/FPW/HankelArrayBasic.lean) | [FPW.HankelPhysical](../lean/FPW/HankelPhysical.lean), [FPW.CircleSelf](../lean/FPW/CircleSelf.lean) |
| [FPW.HankelArrayInverse](../lean/FPW/HankelArrayInverse.lean) | [FPW.HankelArrayRing](../lean/FPW/HankelArrayRing.lean), [FPW.CrossDisk](../lean/FPW/CrossDisk.lean) |
| [FPW.HankelArrayPlane](../lean/FPW/HankelArrayPlane.lean) | [FPW.HankelArrayInverse](../lean/FPW/HankelArrayInverse.lean), [FPW.FocusScattering](../lean/FPW/FocusScattering.lean), [FPW.BoundarySampling](../lean/FPW/BoundarySampling.lean) |
| [FPW.HankelArrayRing](../lean/FPW/HankelArrayRing.lean) | [FPW.HankelArrayBasic](../lean/FPW/HankelArrayBasic.lean), [FPW.RingPhysical](../lean/FPW/RingPhysical.lean) |
| [FPW.HankelArrayTrace](../lean/FPW/HankelArrayTrace.lean) | [FPW.HankelArrayInverse](../lean/FPW/HankelArrayInverse.lean), [FPW.FocusScattering](../lean/FPW/FocusScattering.lean), [FPW.BoundarySampling](../lean/FPW/BoundarySampling.lean) |
| [FPW.HankelBeta](../lean/FPW/HankelBeta.lean) | [FPW.HankelFlux](../lean/FPW/HankelFlux.lean) |
| [FPW.HankelFlux](../lean/FPW/HankelFlux.lean) | [FPW.Hankel](../lean/FPW/Hankel.lean) |
| [FPW.HankelKernel](../lean/FPW/HankelKernel.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.HankelLog](../lean/FPW/HankelLog.lean) | [FPW.HankelWronskian](../lean/FPW/HankelWronskian.lean) |
| [FPW.HankelMoments](../lean/FPW/HankelMoments.lean) | [FPW.HankelKernel](../lean/FPW/HankelKernel.lean) |
| [FPW.HankelODE](../lean/FPW/HankelODE.lean) | [FPW.HankelMoments](../lean/FPW/HankelMoments.lean) |
| [FPW.HankelOrders](../lean/FPW/HankelOrders.lean) | [FPW.HankelPhysical](../lean/FPW/HankelPhysical.lean), [FPW.NicholsonDtN](../lean/FPW/NicholsonDtN.lean), [FPW.BesselAsymptotic](../lean/FPW/BesselAsymptotic.lean), [FPW.ModeBanach](../lean/FPW/ModeBanach.lean) |
| [FPW.HankelPhysical](../lean/FPW/HankelPhysical.lean) | [FPW.HankelBeta](../lean/FPW/HankelBeta.lean), [FPW.LogCircle](../lean/FPW/LogCircle.lean) |
| [FPW.HankelRadiator](../lean/FPW/HankelRadiator.lean) | [FPW.LayerRadiation](../lean/FPW/LayerRadiation.lean), [FPW.Hankel](../lean/FPW/Hankel.lean), [FPW.LogCircle](../lean/FPW/LogCircle.lean) |
| [FPW.HankelWronskian](../lean/FPW/HankelWronskian.lean) | [FPW.HankelODE](../lean/FPW/HankelODE.lean), [FPW.BesselJ](../lean/FPW/BesselJ.lean) |
| [FPW.ImplicitWall](../lean/FPW/ImplicitWall.lean) | [FPW.WallRecovery](../lean/FPW/WallRecovery.lean) |
| [FPW.IncidentAngular](../lean/FPW/IncidentAngular.lean) | [FPW.RegularRadial](../lean/FPW/RegularRadial.lean), [FPW.IncidentWallBasis](../lean/FPW/IncidentWallBasis.lean) |
| [FPW.IncidentAngularRegular](../lean/FPW/IncidentAngularRegular.lean) | [FPW.IncidentAngular](../lean/FPW/IncidentAngular.lean), [FPW.WallOrbit](../lean/FPW/WallOrbit.lean), [FPW.RegularHelmholtz](../lean/FPW/RegularHelmholtz.lean) |
| [FPW.IncidentCurve](../lean/FPW/IncidentCurve.lean) | [FPW.IncidentRead](../lean/FPW/IncidentRead.lean), [FPW.RegularHelmholtz](../lean/FPW/RegularHelmholtz.lean) |
| [FPW.IncidentEndpoint](../lean/FPW/IncidentEndpoint.lean) | [FPW.IncidentEndpointDecay](../lean/FPW/IncidentEndpointDecay.lean), [FPW.IncidentRead](../lean/FPW/IncidentRead.lean) |
| [FPW.IncidentEndpointDecay](../lean/FPW/IncidentEndpointDecay.lean) | [FPW.IncidentPower](../lean/FPW/IncidentPower.lean), [FPW.WallEndpointTrace](../lean/FPW/WallEndpointTrace.lean) |
| [FPW.IncidentPower](../lean/FPW/IncidentPower.lean) | [FPW.WallEndpoint](../lean/FPW/WallEndpoint.lean), [FPW.RegularLift](../lean/FPW/RegularLift.lean) |
| [FPW.IncidentRead](../lean/FPW/IncidentRead.lean) | [FPW.RegularLift](../lean/FPW/RegularLift.lean), [FPW.RegularWave](../lean/FPW/RegularWave.lean) |
| [FPW.IncidentSlope](../lean/FPW/IncidentSlope.lean) | [FPW.IncidentAngularRegular](../lean/FPW/IncidentAngularRegular.lean), [FPW.IncidentEndpointDecay](../lean/FPW/IncidentEndpointDecay.lean), [FPW.IncidentCurve](../lean/FPW/IncidentCurve.lean) |
| [FPW.IncidentWallBasis](../lean/FPW/IncidentWallBasis.lean) | [FPW.WarpCylinder](../lean/FPW/WarpCylinder.lean), [FPW.LogCircle](../lean/FPW/LogCircle.lean) |
| [FPW.IncomingTrace](../lean/FPW/IncomingTrace.lean) | [FPW.IncidentCurve](../lean/FPW/IncidentCurve.lean), [FPW.WallJet](../lean/FPW/WallJet.lean), [FPW.IncidentWallBasis](../lean/FPW/IncidentWallBasis.lean) |
| [FPW.JordanCircle](../lean/FPW/JordanCircle.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.LayerInverse](../lean/FPW/LayerInverse.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.LayerRadiation](../lean/FPW/LayerRadiation.lean) | [FPW.Radiation](../lean/FPW/Radiation.lean) |
| [FPW.LogCircle](../lean/FPW/LogCircle.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean), [FPW.LogCircleAux](../lean/FPW/LogCircleAux.lean) |
| [FPW.LogCircleAux](../lean/FPW/LogCircleAux.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.ModeBanach](../lean/FPW/ModeBanach.lean) | [FPW.ModeBlock](../lean/FPW/ModeBlock.lean), [FPW.ImplicitWall](../lean/FPW/ImplicitWall.lean), [FPW.Nicholson](../lean/FPW/Nicholson.lean), [FPW.BesselZeros](../lean/FPW/BesselZeros.lean) |
| [FPW.ModeBlock](../lean/FPW/ModeBlock.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.Nicholson](../lean/FPW/Nicholson.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.NicholsonBoundary](../lean/FPW/NicholsonBoundary.lean) | [FPW.NicholsonMoment](../lean/FPW/NicholsonMoment.lean) |
| [FPW.NicholsonDtN](../lean/FPW/NicholsonDtN.lean) | [FPW.NicholsonIdentity](../lean/FPW/NicholsonIdentity.lean) |
| [FPW.NicholsonHankel](../lean/FPW/NicholsonHankel.lean) | [FPW.NicholsonTransport](../lean/FPW/NicholsonTransport.lean), [FPW.NicholsonWeight](../lean/FPW/NicholsonWeight.lean) |
| [FPW.NicholsonIdentity](../lean/FPW/NicholsonIdentity.lean) | [FPW.NicholsonBoundary](../lean/FPW/NicholsonBoundary.lean), [FPW.NicholsonHankel](../lean/FPW/NicholsonHankel.lean) |
| [FPW.NicholsonMass](../lean/FPW/NicholsonMass.lean) | [FPW.Nicholson](../lean/FPW/Nicholson.lean) |
| [FPW.NicholsonMean](../lean/FPW/NicholsonMean.lean) | [FPW.NicholsonWeight](../lean/FPW/NicholsonWeight.lean), [FPW.NicholsonMass](../lean/FPW/NicholsonMass.lean) |
| [FPW.NicholsonMoment](../lean/FPW/NicholsonMoment.lean) | [FPW.NicholsonMean](../lean/FPW/NicholsonMean.lean) |
| [FPW.NicholsonTransport](../lean/FPW/NicholsonTransport.lean) | [FPW.Nicholson](../lean/FPW/Nicholson.lean) |
| [FPW.NicholsonWeight](../lean/FPW/NicholsonWeight.lean) | [FPW.Nicholson](../lean/FPW/Nicholson.lean) |
| [FPW.Oscillation](../lean/FPW/Oscillation.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.PhysicalAssembly](../lean/FPW/PhysicalAssembly.lean) | [FPW.Geometry](../lean/FPW/Geometry.lean), [FPW.Radiation](../lean/FPW/Radiation.lean), [FPW.ShapeGeometry](../lean/FPW/ShapeGeometry.lean) |
| [FPW.PhysicalReduction](../lean/FPW/PhysicalReduction.lean) | [FPW.Realization](../lean/FPW/Realization.lean) |
| [FPW.PlaneWave](../lean/FPW/PlaneWave.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.Prelude](../lean/FPW/Prelude.lean) | — |
| [FPW.Radiation](../lean/FPW/Radiation.lean) | [FPW.Contract](../lean/FPW/Contract.lean) |
| [FPW.Realization](../lean/FPW/Realization.lean) | [FPW.PhysicalAssembly](../lean/FPW/PhysicalAssembly.lean), [FPW.CoupledSelection](../lean/FPW/CoupledSelection.lean) |
| [FPW.RegularDecay](../lean/FPW/RegularDecay.lean) | [FPW.RegularFourier](../lean/FPW/RegularFourier.lean), [FPW.BesselAsymptotic](../lean/FPW/BesselAsymptotic.lean) |
| [FPW.RegularEncoding](../lean/FPW/RegularEncoding.lean) | [FPW.RegularSeries](../lean/FPW/RegularSeries.lean), [FPW.RegularEvaluation](../lean/FPW/RegularEvaluation.lean) |
| [FPW.RegularEvaluation](../lean/FPW/RegularEvaluation.lean) | [FPW.RegularInput](../lean/FPW/RegularInput.lean) |
| [FPW.RegularFourier](../lean/FPW/RegularFourier.lean) | [FPW.RegularPolar](../lean/FPW/RegularPolar.lean) |
| [FPW.RegularHelmholtz](../lean/FPW/RegularHelmholtz.lean) | [FPW.RegularWaveSeries](../lean/FPW/RegularWaveSeries.lean) |
| [FPW.RegularInput](../lean/FPW/RegularInput.lean) | [FPW.PhysicalReduction](../lean/FPW/PhysicalReduction.lean), [FPW.BesselAsymptotic](../lean/FPW/BesselAsymptotic.lean), [FPW.BesselRegular](../lean/FPW/BesselRegular.lean) |
| [FPW.RegularLift](../lean/FPW/RegularLift.lean) | [FPW.RegularInput](../lean/FPW/RegularInput.lean), [FPW.RegularSeriesShape](../lean/FPW/RegularSeriesShape.lean) |
| [FPW.RegularPolar](../lean/FPW/RegularPolar.lean) | [FPW.RegularRadial](../lean/FPW/RegularRadial.lean) |
| [FPW.RegularRadial](../lean/FPW/RegularRadial.lean) | [FPW.BesselOrders](../lean/FPW/BesselOrders.lean), [FPW.BesselZeros](../lean/FPW/BesselZeros.lean), [FPW.Oscillation](../lean/FPW/Oscillation.lean), [FPW.PlaneWave](../lean/FPW/PlaneWave.lean) |
| [FPW.RegularSeries](../lean/FPW/RegularSeries.lean) | [FPW.RegularDecay](../lean/FPW/RegularDecay.lean) |
| [FPW.RegularSeriesShape](../lean/FPW/RegularSeriesShape.lean) | [FPW.RegularDecay](../lean/FPW/RegularDecay.lean) |
| [FPW.RegularShift](../lean/FPW/RegularShift.lean) | [FPW.RegularDecay](../lean/FPW/RegularDecay.lean) |
| [FPW.RegularWave](../lean/FPW/RegularWave.lean) | [FPW.RegularEvaluation](../lean/FPW/RegularEvaluation.lean), [FPW.BesselJacobi](../lean/FPW/BesselJacobi.lean), [FPW.RegularDecay](../lean/FPW/RegularDecay.lean) |
| [FPW.RegularWaveLadder](../lean/FPW/RegularWaveLadder.lean) | [FPW.RegularWave](../lean/FPW/RegularWave.lean), [FPW.RegularShift](../lean/FPW/RegularShift.lean) |
| [FPW.RegularWaveSeries](../lean/FPW/RegularWaveSeries.lean) | [FPW.RegularWaveLadder](../lean/FPW/RegularWaveLadder.lean) |
| [FPW.RemoteLayer](../lean/FPW/RemoteLayer.lean) | [FPW.WallLayerKernel](../lean/FPW/WallLayerKernel.lean), [FPW.WallEndpointShape](../lean/FPW/WallEndpointShape.lean), [FPW.CenterSampling](../lean/FPW/CenterSampling.lean) |
| [FPW.RemoteSlope](../lean/FPW/RemoteSlope.lean) | [FPW.RemoteLayer](../lean/FPW/RemoteLayer.lean) |
| [FPW.RemoteVelocity](../lean/FPW/RemoteVelocity.lean) | [FPW.WallEndpointShape](../lean/FPW/WallEndpointShape.lean) |
| [FPW.RemoteWall](../lean/FPW/RemoteWall.lean) | [FPW.RemoteVelocity](../lean/FPW/RemoteVelocity.lean), [FPW.RemoteSlope](../lean/FPW/RemoteSlope.lean), [FPW.WallObservation](../lean/FPW/WallObservation.lean), [FPW.WallOrbit](../lean/FPW/WallOrbit.lean) |
| [FPW.RingEstimate](../lean/FPW/RingEstimate.lean) | [FPW.Circulant](../lean/FPW/Circulant.lean), [FPW.Oscillation](../lean/FPW/Oscillation.lean) |
| [FPW.RingGeometry](../lean/FPW/RingGeometry.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.RingPhysical](../lean/FPW/RingPhysical.lean) | [FPW.Focus](../lean/FPW/Focus.lean), [FPW.HankelPhysical](../lean/FPW/HankelPhysical.lean), [FPW.RingEstimate](../lean/FPW/RingEstimate.lean) |
| [FPW.Scaling](../lean/FPW/Scaling.lean) | [FPW.Contract](../lean/FPW/Contract.lean) |
| [FPW.ShapeGeometry](../lean/FPW/ShapeGeometry.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean), [FPW.ExteriorConnected](../lean/FPW/ExteriorConnected.lean), [FPW.WallRecovery](../lean/FPW/WallRecovery.lean), [FPW.ModeBanach](../lean/FPW/ModeBanach.lean) |
| [FPW.StripAlgebra](../lean/FPW/StripAlgebra.lean) | [FPW.StripKernel](../lean/FPW/StripKernel.lean) |
| [FPW.StripCauchy](../lean/FPW/StripCauchy.lean) | [FPW.StripVolterra](../lean/FPW/StripVolterra.lean) |
| [FPW.StripInverse](../lean/FPW/StripInverse.lean) | [FPW.StripAlgebra](../lean/FPW/StripAlgebra.lean) |
| [FPW.StripKernel](../lean/FPW/StripKernel.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.StripTerminal](../lean/FPW/StripTerminal.lean) | [FPW.StripCauchy](../lean/FPW/StripCauchy.lean) |
| [FPW.StripVolterra](../lean/FPW/StripVolterra.lean) | [FPW.StripInverse](../lean/FPW/StripInverse.lean) |
| [FPW.WallCauchy](../lean/FPW/WallCauchy.lean) | [FPW.WallSolution](../lean/FPW/WallSolution.lean), [FPW.StripTerminal](../lean/FPW/StripTerminal.lean) |
| [FPW.WallDiagonal](../lean/FPW/WallDiagonal.lean) | [FPW.CircleSelf](../lean/FPW/CircleSelf.lean), [FPW.GrafCircle](../lean/FPW/GrafCircle.lean), [FPW.BesselFirst](../lean/FPW/BesselFirst.lean) |
| [FPW.WallDirections](../lean/FPW/WallDirections.lean) | [FPW.WallObservation](../lean/FPW/WallObservation.lean), [FPW.IncomingTrace](../lean/FPW/IncomingTrace.lean) |
| [FPW.WallDivide](../lean/FPW/WallDivide.lean) | [FPW.WarpCylinder](../lean/FPW/WarpCylinder.lean) |
| [FPW.WallEndpoint](../lean/FPW/WallEndpoint.lean) | [FPW.StripInverse](../lean/FPW/StripInverse.lean) |
| [FPW.WallEndpointMerge](../lean/FPW/WallEndpointMerge.lean) | [FPW.WallEndpointTrace](../lean/FPW/WallEndpointTrace.lean), [FPW.WallProblemPhi](../lean/FPW/WallProblemPhi.lean), [FPW.IncidentAngularRegular](../lean/FPW/IncidentAngularRegular.lean), [FPW.IncidentEndpointDecay](../lean/FPW/IncidentEndpointDecay.lean) |
| [FPW.WallEndpointShape](../lean/FPW/WallEndpointShape.lean) | [FPW.WallEndpoint](../lean/FPW/WallEndpoint.lean), [FPW.WarpCylinder](../lean/FPW/WarpCylinder.lean) |
| [FPW.WallEndpointTrace](../lean/FPW/WallEndpointTrace.lean) | [FPW.WallEndpointShape](../lean/FPW/WallEndpointShape.lean), [FPW.WallModesODE](../lean/FPW/WallModesODE.lean), [FPW.WallVariation](../lean/FPW/WallVariation.lean) |
| [FPW.WallFlux](../lean/FPW/WallFlux.lean) | [FPW.StripInverse](../lean/FPW/StripInverse.lean), [FPW.WallProjection](../lean/FPW/WallProjection.lean) |
| [FPW.WallJet](../lean/FPW/WallJet.lean) | [FPW.WallDiagonal](../lean/FPW/WallDiagonal.lean) |
| [FPW.WallLayerKernel](../lean/FPW/WallLayerKernel.lean) | [FPW.HankelPhysical](../lean/FPW/HankelPhysical.lean) |
| [FPW.WallLayerShape](../lean/FPW/WallLayerShape.lean) | [FPW.WallLayerKernel](../lean/FPW/WallLayerKernel.lean), [FPW.WallDivide](../lean/FPW/WallDivide.lean) |
| [FPW.WallModes](../lean/FPW/WallModes.lean) | [FPW.WallOrbit](../lean/FPW/WallOrbit.lean), [FPW.RegularPolar](../lean/FPW/RegularPolar.lean) |
| [FPW.WallModesODE](../lean/FPW/WallModesODE.lean) | [FPW.WallModes](../lean/FPW/WallModes.lean), [FPW.WallCauchy](../lean/FPW/WallCauchy.lean), [FPW.RegularSeries](../lean/FPW/RegularSeries.lean) |
| [FPW.WallObservation](../lean/FPW/WallObservation.lean) | [FPW.WallVariation](../lean/FPW/WallVariation.lean), [FPW.WallSolve](../lean/FPW/WallSolve.lean), [FPW.IncidentWallBasis](../lean/FPW/IncidentWallBasis.lean), [FPW.CenterReturn](../lean/FPW/CenterReturn.lean), [FPW.WarpPullback](../lean/FPW/WarpPullback.lean), [FPW.RegularEvaluation](../lean/FPW/RegularEvaluation.lean) |
| [FPW.WallOrbit](../lean/FPW/WallOrbit.lean) | [FPW.WallSolution](../lean/FPW/WallSolution.lean), [FPW.LogCircle](../lean/FPW/LogCircle.lean) |
| [FPW.WallProblemBase](../lean/FPW/WallProblemBase.lean) | [FPW.WallProblemPhi](../lean/FPW/WallProblemPhi.lean), [FPW.RegularEvaluation](../lean/FPW/RegularEvaluation.lean), [FPW.BesselWave](../lean/FPW/BesselWave.lean) |
| [FPW.WallProblemCenter](../lean/FPW/WallProblemCenter.lean) | [FPW.WallProblemBase](../lean/FPW/WallProblemBase.lean), [FPW.CenterParameters](../lean/FPW/CenterParameters.lean), [FPW.CenterCovariance](../lean/FPW/CenterCovariance.lean), [FPW.CenterCoupling](../lean/FPW/CenterCoupling.lean), [FPW.RegularHelmholtz](../lean/FPW/RegularHelmholtz.lean), [FPW.CenterEndpoint](../lean/FPW/CenterEndpoint.lean) |
| [FPW.WallProblemPhi](../lean/FPW/WallProblemPhi.lean) | [FPW.Realization](../lean/FPW/Realization.lean), [FPW.WarpPullback](../lean/FPW/WarpPullback.lean), [FPW.WallModesODE](../lean/FPW/WallModesODE.lean) |
| [FPW.WallProjection](../lean/FPW/WallProjection.lean) | [FPW.StripAlgebra](../lean/FPW/StripAlgebra.lean), [FPW.ModeBanach](../lean/FPW/ModeBanach.lean), [FPW.WallRecovery](../lean/FPW/WallRecovery.lean) |
| [FPW.WallRecovery](../lean/FPW/WallRecovery.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean) |
| [FPW.WallSolution](../lean/FPW/WallSolution.lean) | [FPW.WallFlux](../lean/FPW/WallFlux.lean), [FPW.WarpCylinder](../lean/FPW/WarpCylinder.lean) |
| [FPW.WallSolve](../lean/FPW/WallSolve.lean) | [FPW.WallJet](../lean/FPW/WallJet.lean), [FPW.CenterArray](../lean/FPW/CenterArray.lean), [FPW.DeformedRadiator](../lean/FPW/DeformedRadiator.lean), [FPW.WallLayerShape](../lean/FPW/WallLayerShape.lean), [FPW.CrossDisk](../lean/FPW/CrossDisk.lean) |
| [FPW.WallVariation](../lean/FPW/WallVariation.lean) | [FPW.GrafCircle](../lean/FPW/GrafCircle.lean), [FPW.WallSolution](../lean/FPW/WallSolution.lean), [FPW.WallDiagonal](../lean/FPW/WallDiagonal.lean) |
| [FPW.WarpCylinder](../lean/FPW/WarpCylinder.lean) | [FPW.Prelude](../lean/FPW/Prelude.lean), [FPW.ModeBanach](../lean/FPW/ModeBanach.lean), [FPW.StripAlgebra](../lean/FPW/StripAlgebra.lean), [FPW.ShapeGeometry](../lean/FPW/ShapeGeometry.lean) |
| [FPW.WarpPullback](../lean/FPW/WarpPullback.lean) | [FPW.WallModes](../lean/FPW/WallModes.lean), [FPW.WallModesODE](../lean/FPW/WallModesODE.lean), [FPW.WarpCylinder](../lean/FPW/WarpCylinder.lean), [FPW.Radiation](../lean/FPW/Radiation.lean) |
| [Exterior.Assembly](../lean/Exterior/Assembly.lean) | [Exterior.Mixed](../lean/Exterior/Mixed.lean), [Exterior.Free](../lean/Exterior/Free.lean), [Rotating.Limit](../lean/Rotating/Limit.lean) |
| [Exterior.BaseTwo](../lean/Exterior/BaseTwo.lean) | [Exterior.Ladder](../lean/Exterior/Ladder.lean), [FPW.Hankel](../lean/FPW/Hankel.lean) |
| [Exterior.CoupledLimit](../lean/Exterior/CoupledLimit.lean) | [Exterior.Assembly](../lean/Exterior/Assembly.lean) |
| [Exterior.Distance](../lean/Exterior/Distance.lean) | [Rotating.Contract](../lean/Rotating/Contract.lean) |
| [Exterior.Family](../lean/Exterior/Family.lean) | [Rotating.Glue](../lean/Rotating/Glue.lean) |
| [Exterior.Free](../lean/Exterior/Free.lean) | [Exterior.BaseTwo](../lean/Exterior/BaseTwo.lean), [Exterior.Raise](../lean/Exterior/Raise.lean) |
| [Exterior.Ladder](../lean/Exterior/Ladder.lean) | [Exterior.Radiation](../lean/Exterior/Radiation.lean) |
| [Exterior.Mixed](../lean/Exterior/Mixed.lean) | [Exterior.Family](../lean/Exterior/Family.lean) |
| [Exterior.Pole](../lean/Exterior/Pole.lean) | [Exterior.Free](../lean/Exterior/Free.lean) |
| [Exterior.Radial](../lean/Exterior/Radial.lean) | [Exterior.Distance](../lean/Exterior/Distance.lean), [Rotating.Spherical](../lean/Rotating/Spherical.lean) |
| [Exterior.Radiation](../lean/Exterior/Radiation.lean) | [Exterior.Source](../lean/Exterior/Source.lean) |
| [Exterior.Raise](../lean/Exterior/Raise.lean) | [Exterior.Ladder](../lean/Exterior/Ladder.lean) |
| [Exterior.Source](../lean/Exterior/Source.lean) | [Exterior.Translate](../lean/Exterior/Translate.lean) |
| [Exterior.Translate](../lean/Exterior/Translate.lean) | [Exterior.Radial](../lean/Exterior/Radial.lean) |
| [LineTest](../lean/LineTest.lean) | [Rotating.Rate](../lean/Rotating/Rate.lean) |
| [RotationTest](../lean/RotationTest.lean) | [Rotating.Geometry](../lean/Rotating/Geometry.lean) |
| [WidthTest](../lean/WidthTest.lean) | [Rotating.Limit](../lean/Rotating/Limit.lean) |
| [PDETest](../lean/PDETest.lean) | [Exterior.Free](../lean/Exterior/Free.lean) |
| [LocalIntegral](../lean/LocalIntegral.lean) | [PDETest](../lean/PDETest.lean) |
| [Packet](../lean/Packet.lean) | [LocalIntegral](../lean/LocalIntegral.lean) |
| [AreaTest](../lean/AreaTest.lean) | [Exterior.Pole](../lean/Exterior/Pole.lean) |
| [RingMass](../lean/RingMass.lean) | [AreaTest](../lean/AreaTest.lean) |
| [RingLimit](../lean/RingLimit.lean) | [RingMass](../lean/RingMass.lean) |
| [FluxTest](../lean/FluxTest.lean) | [RingLimit](../lean/RingLimit.lean), [PDETest](../lean/PDETest.lean) |
| [GreenLocal](../lean/GreenLocal.lean) | [RingMass](../lean/RingMass.lean), [PDETest](../lean/PDETest.lean) |
| [WeakGreen](../lean/WeakGreen.lean) | [GreenLocal](../lean/GreenLocal.lean), [FluxTest](../lean/FluxTest.lean) |
| [InverseTest](../lean/InverseTest.lean) | [WeakGreen](../lean/WeakGreen.lean) |
| [SpliceTest](../lean/SpliceTest.lean) | [InverseTest](../lean/InverseTest.lean), [Packet](../lean/Packet.lean) |
| [EndProduct](../lean/EndProduct.lean) | [Rotating.Critical](../lean/Rotating/Critical.lean) |
| [EndAlgebra](../lean/EndAlgebra.lean) | [EndProduct](../lean/EndProduct.lean) |
| [EndRaise](../lean/EndRaise.lean) | [Rotating.Critical](../lean/Rotating/Critical.lean) |
| [EndTower](../lean/EndTower.lean) | [EndAlgebra](../lean/EndAlgebra.lean), [EndRaise](../lean/EndRaise.lean), [Exterior.Mixed](../lean/Exterior/Mixed.lean) |
| [EndLimit](../lean/EndLimit.lean) | [EndTower](../lean/EndTower.lean), [Exterior.Assembly](../lean/Exterior/Assembly.lean) |
| [Checked](../lean/Checked.lean) | [Exterior](../lean/Exterior.lean), [LineTest](../lean/LineTest.lean), [RotationTest](../lean/RotationTest.lean), [WidthTest](../lean/WidthTest.lean), [SpliceTest](../lean/SpliceTest.lean), [EndLimit](../lean/EndLimit.lean) |
| [LineID](../lean/LineID.lean) | [Checked](../lean/Checked.lean) |
| [LineLimits](../lean/LineLimits.lean) | [LineID](../lean/LineID.lean) |
| [LineODE](../lean/LineODE.lean) | [LineLimits](../lean/LineLimits.lean) |
| [LineRadiation](../lean/LineRadiation.lean) | [LineID](../lean/LineID.lean) |
| [LineProof](../lean/LineProof.lean) | [LineODE](../lean/LineODE.lean), [LineRadiation](../lean/LineRadiation.lean) |
| [RingOperator](../lean/RingOperator.lean) | [LineProof](../lean/LineProof.lean) |
| [ShellTransfer](../lean/ShellTransfer.lean) | [RingOperator](../lean/RingOperator.lean) |
| [ShellPair](../lean/ShellPair.lean) | [ShellTransfer](../lean/ShellTransfer.lean) |
| [ShellGeometry](../lean/ShellGeometry.lean) | [ShellTransfer](../lean/ShellTransfer.lean) |
| [ShellSolve](../lean/ShellSolve.lean) | [ShellGeometry](../lean/ShellGeometry.lean), [ShellPair](../lean/ShellPair.lean) |
| [WeakInverse](../lean/WeakInverse.lean) | [Checked](../lean/Checked.lean) |
| [WeakCut](../lean/WeakCut.lean) | [ShellPair](../lean/ShellPair.lean), [WeakInverse](../lean/WeakInverse.lean) |
| [WeakSolve](../lean/WeakSolve.lean) | [ShellSolve](../lean/ShellSolve.lean), [WeakCut](../lean/WeakCut.lean) |
| [PhysicalLimit](../lean/PhysicalLimit.lean) | [WeakSolve](../lean/WeakSolve.lean) |
| [FeedbackLip](../lean/FeedbackLip.lean) | [Rotating.Return](../lean/Rotating/Return.lean) |
| [FeedbackSelect](../lean/FeedbackSelect.lean) | [FeedbackLip](../lean/FeedbackLip.lean), [FPW.FeedbackAssembly](../lean/FPW/FeedbackAssembly.lean) |
| [FeedbackArray](../lean/FeedbackArray.lean) | [FeedbackSelect](../lean/FeedbackSelect.lean) |
| [CutProduct](../lean/CutProduct.lean) | [SpliceTest](../lean/SpliceTest.lean) |
| [CutLocal](../lean/CutLocal.lean) | [CutProduct](../lean/CutProduct.lean) |
| [CutField](../lean/CutField.lean) | [CutLocal](../lean/CutLocal.lean) |
| [NormLap](../lean/NormLap.lean) | [CutField](../lean/CutField.lean), [Rotating.Meridian](../lean/Rotating/Meridian.lean) |
| [AxisLap](../lean/AxisLap.lean) | [NormLap](../lean/NormLap.lean) |
| [AxisSource](../lean/AxisSource.lean) | [AxisLap](../lean/AxisLap.lean) |
| [Research](../lean/Research.lean) | [PhysicalLimit](../lean/PhysicalLimit.lean), [FeedbackArray](../lean/FeedbackArray.lean), [AxisSource](../lean/AxisSource.lean) |
| [AxisSymmetry](../lean/AxisSymmetry.lean) | [Research](../lean/Research.lean) |
| [AxisRead](../lean/AxisRead.lean) | [AxisSymmetry](../lean/AxisSymmetry.lean) |
| [ScaleLap](../lean/ScaleLap.lean) | [AxisSymmetry](../lean/AxisSymmetry.lean) |
| [ScaleFar](../lean/ScaleFar.lean) | [ScaleLap](../lean/ScaleLap.lean) |
| [ScaleGeometry](../lean/ScaleGeometry.lean) | [ScaleLap](../lean/ScaleLap.lean) |
| [ScaleWave](../lean/ScaleWave.lean) | [ScaleFar](../lean/ScaleFar.lean), [ScaleGeometry](../lean/ScaleGeometry.lean) |
| [AxisField](../lean/AxisField.lean) | [AxisRead](../lean/AxisRead.lean), [ScaleWave](../lean/ScaleWave.lean) |
| [VolumeSplit](../lean/VolumeSplit.lean) | [AxisField](../lean/AxisField.lean) |
| [HalfPolar](../lean/HalfPolar.lean) | [VolumeSplit](../lean/VolumeSplit.lean) |
| [AngleExact](../lean/AngleExact.lean) | [HalfPolar](../lean/HalfPolar.lean) |
| [FiberKernel](../lean/FiberKernel.lean) | [AngleExact](../lean/AngleExact.lean) |
| [VolumeReturn](../lean/VolumeReturn.lean) | [FiberKernel](../lean/FiberKernel.lean) |
| [FiberBounds](../lean/FiberBounds.lean) | [VolumeReturn](../lean/VolumeReturn.lean) |
| [MeridianReturn](../lean/MeridianReturn.lean) | [FiberBounds](../lean/FiberBounds.lean) |
| [CompactShell](../lean/CompactShell.lean) | [MeridianReturn](../lean/MeridianReturn.lean) |
| [AvoidRadius](../lean/AvoidRadius.lean) | [MeridianReturn](../lean/MeridianReturn.lean) |
| [ZeroExterior](../lean/ZeroExterior.lean) | [CompactShell](../lean/CompactShell.lean), [AvoidRadius](../lean/AvoidRadius.lean) |
| [ZeroCritical](../lean/ZeroCritical.lean) | [ZeroExterior](../lean/ZeroExterior.lean) |
| [CircleTrace](../lean/CircleTrace.lean) | [ZeroCritical](../lean/ZeroCritical.lean) |
| [ClassicalColumn](../lean/ClassicalColumn.lean) | [CircleTrace](../lean/CircleTrace.lean) |
| [MiddleField](../lean/MiddleField.lean) | [ClassicalColumn](../lean/ClassicalColumn.lean) |
| [PhysicalWall](../lean/PhysicalWall.lean) | [MiddleField](../lean/MiddleField.lean) |
| [EnergyFreq](../lean/EnergyFreq.lean) | [PhysicalWall](../lean/PhysicalWall.lean) |
| [EnergyLow](../lean/EnergyLow.lean) | [EnergyFreq](../lean/EnergyFreq.lean) |
| [EnergyTotal](../lean/EnergyTotal.lean) | [EnergyLow](../lean/EnergyLow.lean) |
| [EnergySpace](../lean/EnergySpace.lean) | [EnergyTotal](../lean/EnergyTotal.lean) |
| [EnergyMass](../lean/EnergyMass.lean) | [EnergySpace](../lean/EnergySpace.lean) |
| [EnergyBand](../lean/EnergyBand.lean) | [EnergySpace](../lean/EnergySpace.lean) |
| [EnergyCritical](../lean/EnergyCritical.lean) | [EnergyMass](../lean/EnergyMass.lean), [EnergyBand](../lean/EnergyBand.lean) |
| [EnergyShift](../lean/EnergyShift.lean) | [EnergyBand](../lean/EnergyBand.lean) |
| [EnergyReturn](../lean/EnergyReturn.lean) | [EnergyCritical](../lean/EnergyCritical.lean), [EnergyShift](../lean/EnergyShift.lean) |
| [DiskInverse](../lean/DiskInverse.lean) | [EnergyReturn](../lean/EnergyReturn.lean) |
| [DiskObservation](../lean/DiskObservation.lean) | [DiskInverse](../lean/DiskInverse.lean) |
| [ShellCovariance](../lean/ShellCovariance.lean) | [DiskObservation](../lean/DiskObservation.lean) |
| [PullMetric](../lean/PullMetric.lean) | [ShellCovariance](../lean/ShellCovariance.lean) |
| [EnergyForm](../lean/EnergyForm.lean) | [PullMetric](../lean/PullMetric.lean) |
| [EnergyPull](../lean/EnergyPull.lean) | [EnergyForm](../lean/EnergyForm.lean) |
| [EnergyAction](../lean/EnergyAction.lean) | [EnergyForm](../lean/EnergyForm.lean) |
| [EnergyIntegral](../lean/EnergyIntegral.lean) | [EnergyPull](../lean/EnergyPull.lean), [EnergyAction](../lean/EnergyAction.lean) |
| [EnergyPositive](../lean/EnergyPositive.lean) | [EnergyIntegral](../lean/EnergyIntegral.lean) |
| [EnergyDeform](../lean/EnergyDeform.lean) | [EnergyPositive](../lean/EnergyPositive.lean) |
| [IncidentPower](../lean/IncidentPower.lean) | [EnergyDeform](../lean/EnergyDeform.lean) |
| [IncidentCut](../lean/IncidentCut.lean) | [IncidentPower](../lean/IncidentPower.lean) |
| [IncidentJet](../lean/IncidentJet.lean) | [IncidentCut](../lean/IncidentCut.lean) |
| [IncidentFamily](../lean/IncidentFamily.lean) | [IncidentJet](../lean/IncidentJet.lean) |
| [IncidentCritical](../lean/IncidentCritical.lean) | [IncidentFamily](../lean/IncidentFamily.lean) |
| [Regression](../lean/Regression.lean) | [Rotating.RadialKernel](../lean/Rotating/RadialKernel.lean), [Rotating.Strip](../lean/Rotating/Strip.lean), [Rotating.Orbit](../lean/Rotating/Orbit.lean), [FPW.ModeBanach](../lean/FPW/ModeBanach.lean) |
| [WallBranch](../lean/WallBranch.lean) | [IncidentCritical](../lean/IncidentCritical.lean), [Regression](../lean/Regression.lean) |
| [WallImmersion](../lean/WallImmersion.lean) | [WallBranch](../lean/WallBranch.lean) |
| [WallLimit](../lean/WallLimit.lean) | [WallImmersion](../lean/WallImmersion.lean) |
| [Revolution](../lean/Revolution.lean) | [WallLimit](../lean/WallLimit.lean) |
| [Assemble](../lean/Assemble.lean) | [Revolution](../lean/Revolution.lean) |
| [LocalPair](../lean/LocalPair.lean) | [Assemble](../lean/Assemble.lean) |
| [TurnColumn](../lean/TurnColumn.lean) | [LocalPair](../lean/LocalPair.lean) |
| [PhysicalPair](../lean/PhysicalPair.lean) | [TurnColumn](../lean/TurnColumn.lean) |
| [Complement](../lean/Complement.lean) | — |
| [AnalyticBoundary](../lean/AnalyticBoundary.lean) | [Complement](../lean/Complement.lean) |
| [DiskProfile](../lean/DiskProfile.lean) | [PhysicalPair](../lean/PhysicalPair.lean), [AnalyticBoundary](../lean/AnalyticBoundary.lean) |
| [TurnLimit](../lean/TurnLimit.lean) | [DiskProfile](../lean/DiskProfile.lean) |
| [TurnEnergy](../lean/TurnEnergy.lean) | [TurnLimit](../lean/TurnLimit.lean) |
| [TraceReader](../lean/TraceReader.lean) | [FPW.StripInverse](../lean/FPW/StripInverse.lean) |
| [TraceLow](../lean/TraceLow.lean) | [TraceReader](../lean/TraceReader.lean) |
| [TracePhysical](../lean/TracePhysical.lean) | [TurnEnergy](../lean/TurnEnergy.lean), [TraceLow](../lean/TraceLow.lean) |
| [TraceMatch](../lean/TraceMatch.lean) | [TracePhysical](../lean/TracePhysical.lean) |
| [TraceSlice](../lean/TraceSlice.lean) | [TraceMatch](../lean/TraceMatch.lean) |
| [TracePath](../lean/TracePath.lean) | [TraceSlice](../lean/TraceSlice.lean) |
| [TracePull](../lean/TracePull.lean) | [TracePath](../lean/TracePath.lean) |
| [RellichMode](../lean/RellichMode.lean) | — |
| [RellichCircle](../lean/RellichCircle.lean) | [RellichMode](../lean/RellichMode.lean), [MiddleField](../lean/MiddleField.lean) |
| [DiskScale](../lean/DiskScale.lean) | [DiskObservation](../lean/DiskObservation.lean) |
| [EnergyMask](../lean/EnergyMask.lean) | [DiskObservation](../lean/DiskObservation.lean), [IncidentCut](../lean/IncidentCut.lean) |
| [MaskRegion](../lean/MaskRegion.lean) | [EnergyMask](../lean/EnergyMask.lean) |
| [MaskSource](../lean/MaskSource.lean) | [MaskRegion](../lean/MaskRegion.lean) |
| [DiskFree](../lean/DiskFree.lean) | [MaskSource](../lean/MaskSource.lean) |
| [MaskMeasure](../lean/MaskMeasure.lean) | [MaskSource](../lean/MaskSource.lean) |
| [ReturnRings](../lean/ReturnRings.lean) | [DiskScale](../lean/DiskScale.lean), [DiskFree](../lean/DiskFree.lean), [MaskMeasure](../lean/MaskMeasure.lean) |
| [MaskTest](../lean/MaskTest.lean) | [MaskRegion](../lean/MaskRegion.lean), [TurnEnergy](../lean/TurnEnergy.lean) |
| [PlanarReturn](../lean/PlanarReturn.lean) | [ReturnRings](../lean/ReturnRings.lean), [MaskTest](../lean/MaskTest.lean) |
| [RingLayout](../lean/RingLayout.lean) | [PlanarReturn](../lean/PlanarReturn.lean) |
| [EnergyCurrent](../lean/EnergyCurrent.lean) | [MaskMeasure](../lean/MaskMeasure.lean) |
| [RingField](../lean/RingField.lean) | [RingLayout](../lean/RingLayout.lean) |
| [RingCurrent](../lean/RingCurrent.lean) | [EnergyCurrent](../lean/EnergyCurrent.lean), [RingField](../lean/RingField.lean) |
| [RingFlux](../lean/RingFlux.lean) | [RingCurrent](../lean/RingCurrent.lean) |
| [RadialMask](../lean/RadialMask.lean) | [RingFlux](../lean/RingFlux.lean) |
| [AnnularParseval](../lean/AnnularParseval.lean) | [RellichCircle](../lean/RellichCircle.lean) |
| [CircleBalance](../lean/CircleBalance.lean) | [RadialMask](../lean/RadialMask.lean), [AnnularParseval](../lean/AnnularParseval.lean) |
| [WeakRegular](../lean/WeakRegular.lean) | [EnergyCurrent](../lean/EnergyCurrent.lean) |
| [Mollify](../lean/Mollify.lean) | [WeakRegular](../lean/WeakRegular.lean) |
| [AxisSlice](../lean/AxisSlice.lean) | [EnergyReturn](../lean/EnergyReturn.lean), [AxisField](../lean/AxisField.lean), [MaskMeasure](../lean/MaskMeasure.lean) |
| [ShellSource](../lean/ShellSource.lean) | [RingField](../lean/RingField.lean), [AxisSlice](../lean/AxisSlice.lean) |
| [AxisMask](../lean/AxisMask.lean) | [ShellSource](../lean/ShellSource.lean) |
| [PhysicalSource](../lean/PhysicalSource.lean) | [AxisMask](../lean/AxisMask.lean) |
| [MeridianProblem](../lean/MeridianProblem.lean) | [PhysicalSource](../lean/PhysicalSource.lean), [LocalPair](../lean/LocalPair.lean) |
| [WeakLocal](../lean/WeakLocal.lean) | [MeridianProblem](../lean/MeridianProblem.lean) |
| [WeakProblem](../lean/WeakProblem.lean) | [WeakLocal](../lean/WeakLocal.lean) |
| [ReturnCopy](../lean/ReturnCopy.lean) | [WeakProblem](../lean/WeakProblem.lean) |
| [PhysicalScatter](../lean/PhysicalScatter.lean) | [ReturnCopy](../lean/ReturnCopy.lean) |
| [UndoWeight](../lean/UndoWeight.lean) | [PhysicalScatter](../lean/PhysicalScatter.lean), [PhysicalPair](../lean/PhysicalPair.lean) |
| [ChartRealization](../lean/ChartRealization.lean) | [UndoWeight](../lean/UndoWeight.lean) |
| [TestTransport](../lean/TestTransport.lean) | [EnergyCurrent](../lean/EnergyCurrent.lean), [ChartRealization](../lean/ChartRealization.lean) |
| [ChartEnergy](../lean/ChartEnergy.lean) | [TestTransport](../lean/TestTransport.lean) |
| [EnergyApprox](../lean/EnergyApprox.lean) | [Mollify](../lean/Mollify.lean), [ChartEnergy](../lean/ChartEnergy.lean) |
| [CompactGraph](../lean/CompactGraph.lean) | [EnergyApprox](../lean/EnergyApprox.lean) |
| [PullAxes](../lean/PullAxes.lean) | [CompactGraph](../lean/CompactGraph.lean) |
| [PullParts](../lean/PullParts.lean) | [PullAxes](../lean/PullAxes.lean) |
| [PullGradient](../lean/PullGradient.lean) | [PullParts](../lean/PullParts.lean) |
| [PullClosure](../lean/PullClosure.lean) | [PullGradient](../lean/PullGradient.lean) |
| [PullMass](../lean/PullMass.lean) | [PullClosure](../lean/PullClosure.lean) |
| [PullTransport](../lean/PullTransport.lean) | [PullMass](../lean/PullMass.lean), [ChartEnergy](../lean/ChartEnergy.lean) |
| [LiftWave](../lean/LiftWave.lean) | [PullTransport](../lean/PullTransport.lean) |
| [LiftGraph](../lean/LiftGraph.lean) | [LiftWave](../lean/LiftWave.lean) |
| [PullSquare](../lean/PullSquare.lean) | [LiftGraph](../lean/LiftGraph.lean) |
| [InteriorGain](../lean/InteriorGain.lean) | [PullSquare](../lean/PullSquare.lean) |
| [InteriorCut](../lean/InteriorCut.lean) | [InteriorGain](../lean/InteriorGain.lean) |
| [InteriorOrder](../lean/InteriorOrder.lean) | [InteriorCut](../lean/InteriorCut.lean) |
| [InteriorMoments](../lean/InteriorMoments.lean) | [InteriorOrder](../lean/InteriorOrder.lean) |
| [InteriorSmooth](../lean/InteriorSmooth.lean) | [InteriorMoments](../lean/InteriorMoments.lean) |
| [InteriorPatch](../lean/InteriorPatch.lean) | [InteriorSmooth](../lean/InteriorSmooth.lean) |
| [InteriorWeak](../lean/InteriorWeak.lean) | [InteriorPatch](../lean/InteriorPatch.lean) |
| [InteriorFactor](../lean/InteriorFactor.lean) | [InteriorWeak](../lean/InteriorWeak.lean) |
| [InteriorEquation](../lean/InteriorEquation.lean) | [InteriorFactor](../lean/InteriorFactor.lean) |
| [InteriorReturn](../lean/InteriorReturn.lean) | [InteriorEquation](../lean/InteriorEquation.lean) |
| [InteriorAnnulus](../lean/InteriorAnnulus.lean) | [InteriorReturn](../lean/InteriorReturn.lean) |
| [InteriorPhysical](../lean/InteriorPhysical.lean) | [InteriorAnnulus](../lean/InteriorAnnulus.lean) |
| [InteriorSolution](../lean/InteriorSolution.lean) | [InteriorPhysical](../lean/InteriorPhysical.lean) |
| [ChartCoordinates](../lean/ChartCoordinates.lean) | [InteriorSolution](../lean/InteriorSolution.lean) |
| [TraceGradient](../lean/TraceGradient.lean) | [ChartCoordinates](../lean/ChartCoordinates.lean), [TracePull](../lean/TracePull.lean) |
| [TraceSolution](../lean/TraceSolution.lean) | [TraceGradient](../lean/TraceGradient.lean) |
| [TraceZero](../lean/TraceZero.lean) | [TraceSolution](../lean/TraceSolution.lean) |
| [TraceRim](../lean/TraceRim.lean) | [TraceZero](../lean/TraceZero.lean) |
| [ChartCollars](../lean/ChartCollars.lean) | [TraceRim](../lean/TraceRim.lean) |
| [OpenTrace](../lean/OpenTrace.lean) | [TraceZero](../lean/TraceZero.lean) |
| [ModeMaximum](../lean/ModeMaximum.lean) | [OpenTrace](../lean/OpenTrace.lean) |
| [TraceMultiplier](../lean/TraceMultiplier.lean) | [OpenTrace](../lean/OpenTrace.lean) |
| [OpenCylinder](../lean/OpenCylinder.lean) | [ModeMaximum](../lean/ModeMaximum.lean), [TraceMultiplier](../lean/TraceMultiplier.lean) |
| [WallExtension](../lean/WallExtension.lean) | [OpenCylinder](../lean/OpenCylinder.lean) |
| [RimEquation](../lean/RimEquation.lean) | [InteriorSolution](../lean/InteriorSolution.lean) |
| [RimIncident](../lean/RimIncident.lean) | [RimEquation](../lean/RimEquation.lean) |
| [RimSurface](../lean/RimSurface.lean) | [RimIncident](../lean/RimIncident.lean), [WallExtension](../lean/WallExtension.lean) |
| [RimDescent](../lean/RimDescent.lean) | [WallExtension](../lean/WallExtension.lean) |
| [RimState](../lean/RimState.lean) | [RimSurface](../lean/RimSurface.lean), [RimDescent](../lean/RimDescent.lean) |
| [RimPhysical](../lean/RimPhysical.lean) | [RimState](../lean/RimState.lean) |
| [RimEnergy](../lean/RimEnergy.lean) | [RimPhysical](../lean/RimPhysical.lean) |
| [RimRealization](../lean/RimRealization.lean) | [RimEnergy](../lean/RimEnergy.lean) |
| [FlatTransport](../lean/FlatTransport.lean) | [RimRealization](../lean/RimRealization.lean) |
| [FlatState](../lean/FlatState.lean) | [FlatTransport](../lean/FlatTransport.lean) |
| [Motion](../lean/Motion.lean) | [FlatState](../lean/FlatState.lean) |
| [MotionWindow](../lean/MotionWindow.lean) | [Motion](../lean/Motion.lean) |
| [MotionMatrix](../lean/MotionMatrix.lean) | [MotionWindow](../lean/MotionWindow.lean) |
| [Stage](../lean/Stage.lean) | [MotionMatrix](../lean/MotionMatrix.lean) |
| [MoveMeasure](../lean/MoveMeasure.lean) | [Stage](../lean/Stage.lean) |
| [MoveSquare](../lean/MoveSquare.lean) | [MoveMeasure](../lean/MoveMeasure.lean) |
| [MoveEnergy](../lean/MoveEnergy.lean) | [MoveSquare](../lean/MoveSquare.lean) |
| [MoveForm](../lean/MoveForm.lean) | [MoveEnergy](../lean/MoveEnergy.lean) |
| [MoveRead](../lean/MoveRead.lean) | [MoveForm](../lean/MoveForm.lean) |
| [MoveSolve](../lean/MoveSolve.lean) | [MoveRead](../lean/MoveRead.lean) |
| [MoveChange](../lean/MoveChange.lean) | [MoveSolve](../lean/MoveSolve.lean) |
| [MoveSource](../lean/MoveSource.lean) | [MoveSolve](../lean/MoveSolve.lean) |
| [MoveCoupling](../lean/MoveCoupling.lean) | [MoveChange](../lean/MoveChange.lean), [MoveSource](../lean/MoveSource.lean) |
| [MoveJoint](../lean/MoveJoint.lean) | [MoveCoupling](../lean/MoveCoupling.lean) |
| [CurveRead](../lean/CurveRead.lean) | [MoveCoupling](../lean/MoveCoupling.lean) |
| [CurveChart](../lean/CurveChart.lean) | [CurveRead](../lean/CurveRead.lean) |
| [CurveField](../lean/CurveField.lean) | [CurveChart](../lean/CurveChart.lean), [MoveJoint](../lean/MoveJoint.lean) |
| [LogMeasure](../lean/LogMeasure.lean) | [CurveField](../lean/CurveField.lean) |
| [LogArea](../lean/LogArea.lean) | [LogMeasure](../lean/LogMeasure.lean) |
| [LogDensity](../lean/LogDensity.lean) | [LogArea](../lean/LogArea.lean) |
| [LogCollar](../lean/LogCollar.lean) | [LogDensity](../lean/LogDensity.lean) |
| [CurveActual](../lean/CurveActual.lean) | [LogCollar](../lean/LogCollar.lean) |
| [CurveSmooth](../lean/CurveSmooth.lean) | [CurveActual](../lean/CurveActual.lean) |
| [PlanarArray](../bridge/PlanarArray.lean) | [FPW.Counterexample](../lean/FPW/Counterexample.lean), [FeedbackArray](../lean/FeedbackArray.lean), [FPW.FeedbackAssembly](../lean/FPW/FeedbackAssembly.lean) |
| [PlanarLift](../bridge/PlanarLift.lean) | [PlanarArray](../bridge/PlanarArray.lean), [TraceMatch](../lean/TraceMatch.lean) |
| [PlanarSlope](../bridge/PlanarSlope.lean) | [PlanarLift](../bridge/PlanarLift.lean) |
| [PlanarMatch](../bridge/PlanarMatch.lean) | [PlanarSlope](../bridge/PlanarSlope.lean) |
| [PlanarField](../bridge/PlanarField.lean) | [PlanarMatch](../bridge/PlanarMatch.lean) |
| [PlanarUnique](../bridge/PlanarUnique.lean) | [FPW.RegularSeries](../lean/FPW/RegularSeries.lean), [FPW.FarField](../lean/FPW/FarField.lean), [RellichCircle](../lean/RellichCircle.lean) |
| [PlaneTransfer](../bridge/PlaneTransfer.lean) | [CircleBalance](../lean/CircleBalance.lean), [PlanarUnique](../bridge/PlanarUnique.lean) |
| [OuterZero](../bridge/OuterZero.lean) | [PlaneTransfer](../bridge/PlaneTransfer.lean) |
| [WeakContinue](../bridge/WeakContinue.lean) | [Mollify](../lean/Mollify.lean), [PlaneTransfer](../bridge/PlaneTransfer.lean) |
| [WeakUnique](../bridge/WeakUnique.lean) | [OuterZero](../bridge/OuterZero.lean), [WeakContinue](../bridge/WeakContinue.lean) |
| [SolvedFamily](../bridge/SolvedFamily.lean) | [WeakUnique](../bridge/WeakUnique.lean), [Complement](../lean/Complement.lean), [Revolution](../lean/Revolution.lean) |
| [FlatUnique](../bridge/FlatUnique.lean) | [PlaneTransfer](../bridge/PlaneTransfer.lean), [FPW.FluxLimit](../lean/FPW/FluxLimit.lean) |
| [FlatCompare](../bridge/FlatCompare.lean) | [FlatUnique](../bridge/FlatUnique.lean), [FPW.Difference](../lean/FPW/Difference.lean) |
| [FlatPaste](../bridge/FlatPaste.lean) | [FlatCompare](../bridge/FlatCompare.lean) |
| [FlatOuter](../bridge/FlatOuter.lean) | [SolvedFamily](../bridge/SolvedFamily.lean), [FlatState](../lean/FlatState.lean) |
| [FlatIdentify](../bridge/FlatIdentify.lean) | [FlatOuter](../bridge/FlatOuter.lean), [FlatPaste](../bridge/FlatPaste.lean) |
| [SmallDevice](../bridge/SmallDevice.lean) | [PlanarField](../bridge/PlanarField.lean) |
| [ShapeJet](../bridge/ShapeJet.lean) | [SmallDevice](../bridge/SmallDevice.lean) |
| [ShapeLog](../bridge/ShapeLog.lean) | [ShapeJet](../bridge/ShapeJet.lean) |
| [ShapeReflection](../bridge/ShapeReflection.lean) | [ShapeLog](../bridge/ShapeLog.lean) |
| [ShapeBand](../bridge/ShapeBand.lean) | [ShapeReflection](../bridge/ShapeReflection.lean) |
| [ShapeCut](../bridge/ShapeCut.lean) | [ShapeBand](../bridge/ShapeBand.lean) |
| [ShapeBody](../bridge/ShapeBody.lean) | [ShapeCut](../bridge/ShapeCut.lean), [PlaneTransfer](../bridge/PlaneTransfer.lean) |
| [ShapeAct](../bridge/ShapeAct.lean) | [ShapeBody](../bridge/ShapeBody.lean), [SmallDevice](../bridge/SmallDevice.lean) |
| [ShapeHome](../bridge/ShapeHome.lean) | [ShapeAct](../bridge/ShapeAct.lean), [Motion](../lean/Motion.lean) |
| [ShapeCoeff](../bridge/ShapeCoeff.lean) | [MotionMatrix](../lean/MotionMatrix.lean), [ShapeHome](../bridge/ShapeHome.lean) |
| [ShapeSite](../bridge/ShapeSite.lean) | [ShapeCoeff](../bridge/ShapeCoeff.lean), [FlatIdentify](../bridge/FlatIdentify.lean), [Stage](../lean/Stage.lean) |
| [SitePhysical](../bridge/SitePhysical.lean) | [ShapeSite](../bridge/ShapeSite.lean) |
| [SiteFlat](../bridge/SiteFlat.lean) | [SitePhysical](../bridge/SitePhysical.lean) |
| [SiteSolve](../bridge/SiteSolve.lean) | [MoveJoint](../lean/MoveJoint.lean), [SiteFlat](../bridge/SiteFlat.lean) |
| [SiteChange](../bridge/SiteChange.lean) | [MoveChange](../lean/MoveChange.lean), [MoveSource](../lean/MoveSource.lean), [SiteSolve](../bridge/SiteSolve.lean) |
| [SiteForm](../bridge/SiteForm.lean) | [SiteChange](../bridge/SiteChange.lean) |
| [SiteCompare](../bridge/SiteCompare.lean) | [SiteForm](../bridge/SiteForm.lean) |
| [SiteFields](../bridge/SiteFields.lean) | [SiteSolve](../bridge/SiteSolve.lean) |
| [SiteCopy](../bridge/SiteCopy.lean) | [SiteCompare](../bridge/SiteCompare.lean), [SiteFields](../bridge/SiteFields.lean) |
| [WarpSurface](../bridge/WarpSurface.lean) | [SiteCopy](../bridge/SiteCopy.lean), [LogCollar](../lean/LogCollar.lean) |
| [WarpPoints](../bridge/WarpPoints.lean) | [WarpSurface](../bridge/WarpSurface.lean) |
| [WarpLayout](../bridge/WarpLayout.lean) | [WarpPoints](../bridge/WarpPoints.lean) |
| [WarpClear](../bridge/WarpClear.lean) | [WarpLayout](../bridge/WarpLayout.lean) |
| [WarpInstall](../bridge/WarpInstall.lean) | [WarpClear](../bridge/WarpClear.lean) |
| [WarpTube](../bridge/WarpTube.lean) | [WarpInstall](../bridge/WarpInstall.lean) |
| [WarpCover](../bridge/WarpCover.lean) | [WarpTube](../bridge/WarpTube.lean) |
| [WarpAgree](../bridge/WarpAgree.lean) | [WarpCover](../bridge/WarpCover.lean) |
| [WarpBodies](../bridge/WarpBodies.lean) | [WarpAgree](../bridge/WarpAgree.lean) |
| [WarpProfile](../bridge/WarpProfile.lean) | [WarpBodies](../bridge/WarpBodies.lean), [DiskProfile](../lean/DiskProfile.lean) |
| [WarpProfiles](../bridge/WarpProfiles.lean) | [WarpProfile](../bridge/WarpProfile.lean) |
| [WarpRealizes](../bridge/WarpRealizes.lean) | [WarpProfiles](../bridge/WarpProfiles.lean), [RimRealization](../lean/RimRealization.lean) |
| [WarpIdentify](../bridge/WarpIdentify.lean) | [WarpRealizes](../bridge/WarpRealizes.lean) |
| [SpectralRead](../bridge/SpectralRead.lean) | [WarpIdentify](../bridge/WarpIdentify.lean) |
| [SpectralMean](../bridge/SpectralMean.lean) | [SpectralRead](../bridge/SpectralRead.lean) |
| [SpectralHeight](../bridge/SpectralHeight.lean) | [SpectralRead](../bridge/SpectralRead.lean) |
| [SpectralShape](../bridge/SpectralShape.lean) | [SpectralHeight](../bridge/SpectralHeight.lean), [SpectralMean](../bridge/SpectralMean.lean) |
| [SpectralPotential](../bridge/SpectralPotential.lean) | [SpectralShape](../bridge/SpectralShape.lean) |
| [SpectralEnd](../bridge/SpectralEnd.lean) | [SpectralShape](../bridge/SpectralShape.lean) |
| [SpectralCut](../bridge/SpectralCut.lean) | [SpectralPotential](../bridge/SpectralPotential.lean), [SpectralEnd](../bridge/SpectralEnd.lean) |
| [ArenaInputs](../bridge/ArenaInputs.lean) | [SpectralCut](../bridge/SpectralCut.lean), [CurveSmooth](../lean/CurveSmooth.lean), [TurnLimit](../lean/TurnLimit.lean) |
| [ArenaLive](../bridge/ArenaLive.lean) | [ArenaInputs](../bridge/ArenaInputs.lean) |
| [ArenaTrace](../bridge/ArenaTrace.lean) | [ArenaLive](../bridge/ArenaLive.lean) |
| [ArenaChart](../bridge/ArenaChart.lean) | [ArenaTrace](../bridge/ArenaTrace.lean) |
| [ArenaSpin](../bridge/ArenaSpin.lean) | [ArenaChart](../bridge/ArenaChart.lean) |
| [ArenaPhysical](../bridge/ArenaPhysical.lean) | [ArenaSpin](../bridge/ArenaSpin.lean) |
| [ArenaFlat](../bridge/ArenaFlat.lean) | [ArenaChart](../bridge/ArenaChart.lean) |
| [ArenaMatch](../bridge/ArenaMatch.lean) | [ArenaPhysical](../bridge/ArenaPhysical.lean), [ArenaFlat](../bridge/ArenaFlat.lean) |
| [AllDimensions](../bridge/AllDimensions.lean) | [ArenaMatch](../bridge/ArenaMatch.lean) |
| [Exterior](../lean/Exterior.lean) | [Rotating](../lean/Rotating.lean), [Exterior.Pole](../lean/Exterior/Pole.lean), [Exterior.CoupledLimit](../lean/Exterior/CoupledLimit.lean) |
| [Rotating](../lean/Rotating.lean) | [Rotating.Glue](../lean/Rotating/Glue.lean), [Rotating.Geometry](../lean/Rotating/Geometry.lean), [Rotating.Kernel](../lean/Rotating/Kernel.lean), [Rotating.Meridian](../lean/Rotating/Meridian.lean), [Rotating.Orbit](../lean/Rotating/Orbit.lean), [Rotating.Potential](../lean/Rotating/Potential.lean), [Rotating.Limit](../lean/Rotating/Limit.lean), [Rotating.Rate](../lean/Rotating/Rate.lean), [Rotating.Return](../lean/Rotating/Return.lean) |
