import RellichCircle
noncomputable section
namespace Rotating.RellichMode
open Filter Topology Set MeasureTheory Circle AddCircle
open scoped RealInnerProductSpace Real
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 900000

theorem flux_sum (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (pf : Function.Periodic f (2*π)) (pg : Function.Periodic g (2*π)) :
    HasSum (fun n => ⟪mean n g,Complex.I * mean n f⟫)
      ((2*π)⁻¹ * (∫ t in (0:ℝ)..2*π, ⟪g t,Complex.I * f t⟫)) := by
  obtain ⟨G,hG⟩ := trace_of_periodic hg pg
  obtain ⟨F,hF⟩ := trace_of_periodic (f := fun t => Complex.I * f t) (continuous_const.mul hf : Continuous (fun t => Complex.I * f t))
    (fun t => congrArg (Complex.I * ·) (pf t))
  have hread : ⟪read G,read F⟫ = (2*π)⁻¹ * (∫ t in (0:ℝ)..2*π, ⟪g t,Complex.I * f t⟫) := by
    rw [L2.inner_def]
    calc
      _ = ∫ t : LogTheta, ⟪G t,F t⟫ ∂haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [read_eq G,read_eq F] with t ht ht'
        rw [ht,ht']
      _ = _ := by
        rw [integral_haarAddCircle,← AddCircle.intervalIntegral_preimage _ 0,zero_add]
        simp only [hF,hG,smul_eq_mul]
  have hzero : ⟪fourierBasis.repr (read G),fourierBasis.repr (read F)⟫ = ⟪read G,read F⟫ := by
    have h := norm_sub_sq_real (fourierBasis.repr (read G)) (fourierBasis.repr (read F))
    rw [← map_sub] at h
    simp only [LinearIsometryEquiv.norm_map] at h
    linarith only [h,norm_sub_sq_real (read G) (read F)]
  have hs := lp.hasSum_inner (𝕜 := ℝ) (fourierBasis.repr (read G)) (fourierBasis.repr (read F))
  rw [hzero,hread] at hs
  apply hs.congr_fun
  intro n
  rw [read_coeff hG,read_coeff hF,mean_mul]

variable {c : ℝ} {U V W D B : Function2}
def net (U V : Function2) (r : ℝ) := r * (∫ t in (0:ℝ)..2*π, ⟪V r t,Complex.I * U r t⟫)

theorem Exterior.total_flux (h : Exterior c U V W D B) {r : ℝ} (hr : c < r) :
    HasSum (fun j => flux (mode U j) (mode V j) r) ((2*π)⁻¹ * net U V r) := by
  have hs := (flux_sum _ _ (continuous_slice h.value hr) (continuous_slice h.first hr)
    (h.period r hr) (h.deriv_period hr)).mul_left r
  rw [mul_left_comm] at hs
  exact hs

theorem Exterior.constant_flux (h : Exterior c U V W D B) {r a : ℝ} (hr : c < r) (ha : c < a) :
    net U V r = net U V a := by
  have hs := h.total_flux hr
  have ht := h.total_flux ha
  apply mul_left_cancel₀ (by positivity : (2*π)⁻¹ ≠ 0)
  exact hs.unique (ht.congr_fun fun j => (h.modes j).conserved h.radius hr ha)

theorem Exterior.polar_flux (h : Exterior c U V W D B) {r : ℝ} (hr : c < r) :
    r * (∫ t in Ioo (-π) π, ⟪V r t,Complex.I * U r t⟫) = net U V r := by
  have hp : Function.Periodic (fun t => ⟪V r t,Complex.I * U r t⟫) (2*π) := by
    intro t
    simp only [h.period r hr t,h.deriv_period hr t]
  have he := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring,zero_add,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo] at he
  rw [he,net]

end Rotating.RellichMode
#print axioms Rotating.RellichMode.Exterior.constant_flux
