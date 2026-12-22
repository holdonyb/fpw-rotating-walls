import ClassicalColumn
import Mathlib.Analysis.Fourier.AddCircle

/-! Pointwise interpretation on all circles. The lift to AddCircle
uses the formulas in FPW.RegularSeries and WallModesODE at ecb4057. -/
noncomputable section
namespace Rotating.Circle
open MeasureTheory Set Filter Topology FPW FPW.StripPacked FPW.WallProjection AddCircle
open scoped Real

local instance : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩
abbrev LogTheta := AddCircle (2 * π)

theorem fourier_osc (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (2 * π)) = oscExp ((n : ℝ) * t) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourier_coe_apply, oscExp]
  congr 1
  push_cast
  field_simp

theorem mean_eq_fourierCoeff {f : ℝ → ℂ} {Z : LogTheta → ℂ}
    (hZ : ∀ t : ℝ, Z t = f t) (n : ℤ) :
    mean n f = fourierCoeff Z n := by
  rw [mean, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul,
    one_div, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul, fourier_osc, Int.cast_neg, hZ]
  rfl

theorem trace_of_periodic {f : ℝ → ℂ} (h : Continuous f)
    (hp : Function.Periodic f (2*π)) :
    ∃ Z : C(LogTheta, ℂ), ∀ t : ℝ, Z t = f t := by
  have he : liftIoc (2*π) 0 f = hp.lift := by
    funext y
    let t : ℝ := (equivIoc (2*π) 0 y).val
    have hty : (t : LogTheta) = y := coe_equivIoc
    change f t = hp.lift y
    exact (hp.lift_coe t).symm.trans (congrArg hp.lift hty)
  have hc := liftIoc_zero_continuous hp.eq.symm h.continuousOn
  rw [he] at hc
  exact ⟨⟨hp.lift, hc⟩, hp.lift_coe⟩

theorem reconstruct {f : ℝ → ℂ} {c : ℤ → ℂ} (hc : Continuous f)
    (hp : Function.Periodic f (2*π)) (hm : ∀ j, c j = mean j f)
    (hs : Summable (fun j => ‖c j‖)) (t : ℝ) :
    HasSum (fun j => c j * wallPhase t ^ j) (f t) := by
  obtain ⟨Z,hZ⟩ := trace_of_periodic hc hp
  have he : fourierCoeff Z = c := funext fun j =>
    ((hm j).trans (mean_eq_fourierCoeff hZ j)).symm
  have h1 : Summable (fourierCoeff Z) := by rw [he];exact hs.of_norm
  have h := has_pointwise_sum_fourier_series_of_summable h1 (t : LogTheta)
  have eq (j : ℤ) : fourier j (t : LogTheta) = wallPhase t ^ j := by
    rw [fourier_osc,wallPhase,oscExp,← Complex.exp_int_mul]
    push_cast
    ring_nf
  simpa only [he,eq,smul_eq_mul,hZ] using h

variable {L : ℝ} {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}
theorem middle_field (w : Column hL hs K) {f : ℝ → ℂ} (hc : Continuous f)
    (hp : Function.Periodic f (2*π)) (hm : ∀ j, w.u j L = mean j f) (t : ℝ) :
    middleValue L (s+1) w.packed t = f t := by
  have hi : L ∈ Icc 0 (2*L) := ⟨hL.le,by linarith⟩
  exact (reconstruct hc hp (fun j => (w.band.2 j hi).trans (hm j))
    (summable_raw (by linarith) (by omega) w.packed hi) t).tsum_eq

theorem potential_expansion {V : Function2} {C : StripPacked (2*L)}
    (hV : ∀ x ∈ Ioo 0 (2*L), Continuous (V x) ∧ Function.Periodic (V x) (2*π))
    (hm : ∀ x ∈ Ioo 0 (2*L), ∀ j, raw s C j x = mean j (V x))
    (hL : 0 < L) (hs : 1 ≤ s) : Represents s C V := by
  intro x hx
  have h := summable_raw (by linarith : 0 < 2*L) hs C (Ioo_subset_Icc_self hx)
  exact ⟨h,reconstruct (hV x hx).1 (hV x hx).2 (hm x hx) h⟩

end Rotating.Circle
#print axioms Rotating.Circle.middle_field
