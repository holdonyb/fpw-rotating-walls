import OpenTrace

noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Filter Set Topology FPW Circle
open scoped Real ENNReal
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 1250000

def fourierTrace (Z : C(Angle,ℂ)) : StripEndpoint :=
  (@fourierBasis (2*π) _).repr (ContinuousMap.toLp 2 angular ℝ Z)

theorem fourierTrace_norm (Z : C(Angle,ℂ)) :
    ‖fourierTrace Z‖ = ‖ContinuousMap.toLp 2 angular ℝ Z‖ :=
  (@fourierBasis (2*π) _).repr.norm_map _

theorem fourierTrace_eq {Z : C(Angle,ℂ)} {f : ℝ → ℂ}
    (hz : ∀ t : ℝ, Z t = f t) (j : ℤ) :
    fourierTrace Z j = mean j f := by
  unfold fourierTrace
  rw [fourierBasis_repr,mean_eq_fourierCoeff hz]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) angular Z] with t ht
  rw [ht]

/-- An angular L² bound controls all modes of the product at once.
There is no uniform continuity assumption at the initial circle. -/
theorem product_bound {f g : ℝ → ℂ} {v : StripEndpoint} {B : ℝ}
    (hc : Continuous f) (hp : Function.Periodic f (2*π))
    (hg : Continuous g) (hq : Function.Periodic g (2*π))
    (he : ∀ j, v j = mean j f) (hb : ∀ t ∈ Icc 0 (2*π), ‖g t‖ ≤ B)
    (j : ℤ) : ‖mean j (fun t => g t * f t)‖ ≤ B * ‖v‖ := by
  obtain ⟨Z,hZ⟩ := trace_of_periodic hc hp
  obtain ⟨W,hW⟩ := trace_of_periodic hg hq
  have hv : v = fourierTrace Z :=
    lp.ext (funext fun i => (he i).trans (fourierTrace_eq hZ i).symm)
  have hprod (t : ℝ) : (W * Z) t = g t * f t := by
    rw [ContinuousMap.mul_apply,hW,hZ]
  rw [← fourierTrace_eq hprod,hv]
  apply (lp.norm_apply_le_norm (by norm_num) (fourierTrace (W*Z)) j).trans
  rw [fourierTrace_norm,fourierTrace_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) angular (W*Z),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) angular Z] with t ht hz
  rw [ht,hz,ContinuousMap.mul_apply,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let s := AddCircle.equivIoc (2*π) 0 t
  have hs : (s.val : Angle) = t := AddCircle.coe_equivIoc
  rw [← hs,hW]
  exact hb s.val ⟨s.property.1.le,by simpa using s.property.2⟩

end Rotating.TraceReader
#print axioms Rotating.TraceReader.product_bound
