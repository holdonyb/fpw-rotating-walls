import Rotating.Kernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! In the half-angle variable there are no singular endpoint weights. -/
noncomputable section
namespace Rotating
open Real MeasureTheory


def chord (H θ : ℝ) := H * Real.sin θ * Real.cos θ
def angleU (θ : ℝ) := Real.sin θ ^ 2

theorem chord_deriv (H θ : ℝ) :
    HasDerivAt (chord H) (H*(1-2*angleU θ)) θ := by
  have hh := ((Real.hasDerivAt_sin θ).const_mul H).fun_mul (Real.hasDerivAt_cos θ)
  have h : H * cos θ * cos θ + H * sin θ * -sin θ = H*(1-2*angleU θ) := by
    unfold angleU
    linear_combination H * Real.sin_sq_add_cos_sq θ
  rw [h] at hh
  exact hh

def angWeight (H : ℝ) (m : ℕ) (p : ℝ → ℝ) (θ : ℝ) :=
  chord H θ ^ m * p (angleU θ)

theorem angWeight_deriv (H θ : ℝ) {m : ℕ} (hm : 0 < m) {p : ℝ → ℝ}
    (hp : DifferentiableAt ℝ p (angleU θ)) :
    HasDerivAt (angWeight H m p) ((m : ℝ) * H * angWeight H (m-1) (step m p) θ) θ := by
  have hu : HasDerivAt angleU (2 * sin θ * cos θ) θ := by
    simpa [angleU] using! (Real.hasDerivAt_sin θ).pow 2
  have h := ((chord_deriv H θ).pow m).mul (hp.hasDerivAt.comp θ hu)
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : chord H θ ^ m = chord H θ ^ (m-1) * chord H θ := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  convert! h using 1
  simp only [angWeight,Pi.pow_apply,Function.comp_apply,hpow,step]
  unfold chord angleU
  rw [show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ] ]
  field_simp


def angular (H : ℝ) (m : ℕ) (p : ℝ → ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..π/2, (angWeight H m p θ : ℂ) * g θ

/-- Apply with g(θ)=G_n(sqrt(D²+H² sin² θ)), m=n-2.
The hypothesis on dg uses the radial derivative recursion. -/
theorem angular_recurrence (H : ℝ) {m : ℕ} (hm : 0 < m) {p : ℝ → ℝ}
    (hp : Differentiable ℝ p) (hd : Continuous (deriv p))
    {g v : ℝ → ℂ} (hv : Continuous v)
    (dg : ∀ θ, HasDerivAt g ((-2 * (π : ℂ) * H) * chord H θ * v θ) θ) :
    2 * (π : ℂ) * H * angular H (m+1) p v =
      (m : ℂ) * H * angular H (m-1) (step m p) g := by
  let w := fun θ => (angWeight H m p θ : ℂ)
  let dw := fun θ => (↑((m : ℝ) * H * angWeight H (m-1) (step m p) θ) : ℂ)
  let dg' := fun θ => (-2 * (π : ℂ) * H) * chord H θ * v θ
  have hw : ∀ θ, HasDerivAt w (dw θ) θ := fun θ => (angWeight_deriv H θ hm (hp _)).ofReal_comp
  have hc : Continuous dw := by
    have hpc := hp.continuous
    unfold dw angWeight chord step angleU
    fun_prop
  have dc : Continuous dg' := by unfold dg' chord; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := (0:ℝ)) (b := π/2) (u := w) (v := g) (u' := dw) (v' := dg')
    (fun θ _ => (hw θ).hasDerivWithinAt) (fun θ _ => (dg θ).hasDerivWithinAt)
    (hc.intervalIntegrable _ _) (dc.intervalIntegrable _ _)
  have wz : w 0 = 0 := by simp [w,angWeight,chord,zero_pow hm.ne']
  have we : w (π/2) = 0 := by simp [w,angWeight,chord,zero_pow hm.ne']
  rw [we,wz,zero_mul,zero_mul,sub_zero,zero_sub] at h
  have lhs : (fun θ => w θ * dg' θ) = (fun θ => -(2 * (π : ℂ) * H) *
      ((angWeight H (m+1) p θ : ℂ) * v θ)) := by
    funext θ
    simp only [w,dg',angWeight,pow_succ,Complex.ofReal_mul]
    ring
  have rhs : (fun θ => dw θ * g θ) = (fun θ => (m : ℂ) * H *
      ((angWeight H (m-1) (step m p) θ : ℂ) * g θ)) := by
    funext θ
    simp only [dw,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  rw [lhs,rhs,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    neg_mul, neg_inj] at h
  exact h

end Rotating



