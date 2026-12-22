import LogArea
noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Set Filter Topology Metric Energy
open scoped Real ENNReal
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 4096

namespace LogMap
variable {c : ℂ} {r T : ℝ}

theorem density (c : ℂ) (hr : 0 < r) (T : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      Measure.map (spir c r) (StripMeasure.restrict (band T)) ≤ C • volume := by
  obtain ⟨m,hm,hM⟩ := det_min c hr T
  have h0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hf : ENNReal.ofReal m ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨(ENNReal.ofReal m)⁻¹,ENNReal.inv_ne_zero.mpr hf,
    ENNReal.inv_ne_top.mpr h0,?_⟩
  apply (Measure.map_mono (comparison T) (spir_cont c r).measurable).trans
  have he : spir c r ∘ toAngle = ringMap c r ∘ logCoord :=
    funext fun p => spir_real c r p.1 p.2
  rw [Measure.map_map (spir_cont c r).measurable toAngle_meas,he,
    ← Measure.map_map (ring_diff c r).continuous.measurable coords_preserve.measurable,coord_map]
  apply Measure.le_iff.mpr
  intro s hs
  have hp := (ring_diff c r).continuous.measurable hs
  rw [Measure.map_apply (ring_diff c r).continuous.measurable hs,
    Measure.restrict_apply hp,Measure.smul_apply,smul_eq_mul]
  let D := ringMap c r ⁻¹' s ∩ strip T
  have hi : InjOn (ringMap c r) D := (injective c hr T).mono inter_subset_right
  have hb : ENNReal.ofReal m * volume D ≤ volume s := by
    rw [← setLIntegral_const]
    calc
      _ ≤ ∫⁻ z in D, ENNReal.ofReal |(fderiv ℝ (ringMap c r) z).det| ∂volume := by
        apply setLIntegral_mono' (hp.inter (strip_meas T))
        exact fun z hz => ENNReal.ofReal_le_ofReal (hM _ hz.2)
      _ = volume (ringMap c r '' D) := lintegral_abs_det_fderiv_eq_addHaar_image
        volume (hp.inter (strip_meas T))
        (fun z _ => ((ring_diff c r).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt) hi
      _ ≤ volume s := measure_mono (image_subset_iff.mpr inter_subset_left)
  exact (ENNReal.inv_mul_cancel_left h0 hf).symm.le.trans (mul_le_mul_right hb _)

variable {F : Plane ≃ₜ Plane}
def coord (E : ℂ ≃ₗᵢ[ℝ] Plane) (F : Plane ≃ₜ Plane) (c : ℂ) (r : ℝ) :=
  F ∘ E ∘ spir c r

theorem coord_cont (E : ℂ ≃ₗᵢ[ℝ] Plane) (F : Plane ≃ₜ Plane) (c : ℂ) (r : ℝ) :
    Continuous (coord E F c r) :=
  F.continuous.comp (E.continuous.comp (spir_cont c r))

theorem push (E : ℂ ≃ₗᵢ[ℝ] Plane) (hF : Energy.Coordinates.ProperMove F)
    (c : ℂ) (hr : 0 < r) (T : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      Measure.map (coord E F c r) (StripMeasure.restrict (band T)) ≤ C • volume := by
  obtain ⟨C,hC,hC',hc⟩ := density c hr T
  obtain ⟨D,hD,hD',hd⟩ := hF.density
  refine ⟨C*D,mul_ne_zero hC hD,ENNReal.mul_ne_top hC' hD',?_⟩
  have hm : MeasurePreserving E volume volume := E.measurePreserving
  have he := Measure.map_mono hc hm.measurable
  rw [Measure.map_smul,hm.map_eq,Measure.map_map hm.measurable (spir_cont c r).measurable] at he
  have ht := Measure.map_mono he F.continuous.measurable
  rw [Measure.map_smul,Measure.map_map F.continuous.measurable
    (E.continuous.comp (spir_cont c r)).measurable] at ht
  rw [mul_smul]
  refine ht.trans (Measure.le_iff.mpr ?_)
  intro s hs
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (hd s) _

end LogMap
end Rotating.TraceReader
#print axioms Rotating.TraceReader.LogMap.push
