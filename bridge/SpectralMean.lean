import SpectralRead
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

open AddCircle
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
variable {x : ℝ}

theorem mean_one (n : ℤ) : Circle.mean n (fun _ => 1) = if n = 0 then 1 else 0 := by
  have he : ∀ t : ℝ, (fourier 0 : C(Circle.LogTheta,ℂ)) (t : Circle.LogTheta) = 1 := by
    intro t
    simp
  rw [Circle.mean_eq_fourierCoeff he,fourierCoeff_fourier]
  by_cases hn : n = 0
  · subst n;simp
  rw [Pi.single_eq_of_ne hn,if_neg hn]

theorem mean_value (U : Band) (hx : x ∈ Icc 0 T) (n : ℤ) :
    Circle.mean n (value U x) = raw 5 U n x := by
  have h := Circle.convolution_mean (c := fun j => raw 5 U j x) n (summable_raw hT h5 U hx)
    (value_sum U hx) (continuous_const (y := (1:ℂ)))
  simp only [mul_one,mean_one] at h
  rw [h,tsum_eq_single n]
  · simp
  intro j hj
  simp [sub_ne_zero.mpr hj.symm]

theorem cont_value (U : Band) (hx : x ∈ Icc 0 T) : Continuous (value U x) := by
  apply continuous_tsum (u := fun n => ‖raw 5 U n x‖)
  · exact fun n => continuous_const.mul
      ((show Continuous wallPhase from by unfold wallPhase;fun_prop).zpow₀ n
        (fun _ => Or.inl (Complex.exp_ne_zero _)))
  · exact summable_raw hT h5 U hx
  intro n θ
  simp only [norm_mul,norm_zpow,show ‖wallPhase θ‖ = 1 from Complex.norm_exp_ofReal_mul_I θ,
    one_zpow,mul_one,le_refl]

theorem period_value (U : Band) (x : ℝ) : Function.Periodic (value U x) (2*π) := by
  intro θ
  have h : wallPhase (θ+2*π) = wallPhase θ := by
    simp only [wallPhase,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul]
    exact Complex.exp_periodic _
  simp only [value,h]

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.mean_value
#print axioms Rotating.Shape.Spectral.cont_value
