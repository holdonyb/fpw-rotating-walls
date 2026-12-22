import LogDensity
noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Set Filter Topology Metric Energy
open scoped Real ENNReal
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 4096


namespace LogMap
variable {F : Plane ≃ₜ Plane} {T r L : ℝ}
    (E : ℂ ≃ₗᵢ[ℝ] Plane) (hF : Energy.Coordinates.ProperMove F) (c : ℂ)

def velocity (E : ℂ ≃ₗᵢ[ℝ] Plane) (F : Plane ≃ₜ Plane) (c : ℂ) (r : ℝ) (z : ℝ × Angle) :=
  fderiv ℝ F (E (spir c r z)) (E (spir c r z - c))

include hF

theorem velocity_cont (r : ℝ) : Continuous (velocity E F c r) :=
  (hF.forward.continuous_fderiv_apply one_ne_zero).comp
    ((E.continuous.comp (spir_cont c r)).prodMk
      (E.continuous.comp ((spir_cont c r).sub continuous_const)))

theorem radial (r : ℝ) (z : ℝ × Angle) :
    HasDerivAt (fun x => coord E F c r (x,z.2)) (velocity E F c r z) z.1 := by
  have h : HasDerivAt (fun x => spir c r (x,z.2)) (spir c r z-c) z.1 := by
    simpa [spir] using! ((((hasDerivAt_id' z.1).ofReal_comp.cexp).const_mul
      (r:ℂ)).mul_const (unit z.2)).const_add c
  exact ((hF.forward.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt z.1
    (E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h))

theorem bounded (r T : ℝ) (i : Fin 2) :
    MemLp ((band T).indicator (fun z => velocity E F c r z i)) ∞ StripMeasure := by
  have hc : Continuous (fun z => velocity E F c r z i) :=
    (EuclideanSpace.proj i).continuous.comp (velocity_cont E hF c r)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := Angle))).exists_bound_of_continuousOn
    (s := Icc 0 T ×ˢ univ) hc.continuousOn
  apply (memLp_indicator_iff_restrict (measurable_band T)).mpr
  apply memLp_top_of_bound hc.aestronglyMeasurable M
  exact (ae_restrict_mem (measurable_band T)).mono
    (fun z hz => hM z ⟨Ioo_subset_Icc_self hz.1,trivial⟩)

def column (hr : 0 < r) (T : ℝ) : Coordinates T where
  P := coord E F c r
  measurable := (coord_cont E F c r).measurable
  C := (push E hF c hr T).choose
  positive := (push E hF c hr T).choose_spec.1
  finite := (push E hF c hr T).choose_spec.2.1
  density := (push E hF c hr T).choose_spec.2.2
  speed i := (bounded E hF c r T i).toLp _

theorem collar (hr : 0 < r) (hT : 0 < 2*L) {Ω : Set Plane}
    (hw : ∀ t : ℝ, coord E F c r (0,t) ∉ Ω) :
    Coordinates.Collar (column E hF c hr (2*L)) Ω (velocity E F c r) := by
  have ht : Continuous toAngle := continuous_id.prodMap (AddCircle.continuous_mk' (2*π))
  refine ⟨hT,hw,((coord_cont E F c r).comp ht).continuousOn,
    ((velocity_cont E hF c r).comp ht).continuousOn,?_,fun z _ => radial E hF c r z⟩
  intro i
  filter_upwards [(bounded E hF c r (2*L) i).coeFn_toLp] with z hz hm
  exact hz.trans (indicator_of_mem hm _)

end LogMap
end Rotating.TraceReader
#print axioms Rotating.TraceReader.LogMap.collar
