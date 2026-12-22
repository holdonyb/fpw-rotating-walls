import Rotating.AngularLimit
import Mathlib.Tactic.GCongr

/-! Dimension four. Exact mirror term plus the weighted remainder. -/
noncomputable section
namespace Rotating
open Real Filter Topology
open scoped Interval

def remainder (p : ℝ → ℝ) (g : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (↑(deriv p (angleU θ) * (2 * sin θ * cos θ)) : ℂ) * g θ

theorem four_identity (H : ℝ) {p : ℝ → ℝ} (hp : Generated p)
    {g v : ℝ → ℂ} (hv : Continuous v)
    (dg : ∀ θ, HasDerivAt g ((-2 * (π : ℂ) * H) * chord H θ * v θ) θ) :
    2 * (π : ℂ) * H * angular H 1 p v =
      g 0 - (p 1 : ℂ) * g (π/2) + ∫ θ in (0 : ℝ)..π/2, remainder p g θ := by
  let w := fun θ => (p (angleU θ) : ℂ)
  let dw := fun θ => (↑(deriv p (angleU θ) * (2 * sin θ * cos θ)) : ℂ)
  let dg' := fun θ => (-2 * (π : ℂ) * H) * chord H θ * v θ
  have hq : ContDiff ℝ 1 p := by simpa using hp.smooth 1
  have hw : ∀ θ, HasDerivAt w (dw θ) θ := by
    intro θ
    have hu : HasDerivAt angleU (2 * sin θ * cos θ) θ := by
      simpa [angleU] using! (Real.hasDerivAt_sin θ).pow 2
    exact (((hq.differentiable one_ne_zero) _).hasDerivAt.comp θ hu).ofReal_comp
  have hc : Continuous dw := by
    have hpc := hq.continuous_deriv_one
    unfold dw angleU
    fun_prop
  have dc : Continuous dg' := by unfold dg' chord; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := (0:ℝ)) (b := π/2) (u := w) (v := g) (u' := dw) (v' := dg')
    (fun θ _ => (hw θ).hasDerivWithinAt) (fun θ _ => (dg θ).hasDerivWithinAt)
    (hc.intervalIntegrable _ _) (dc.intervalIntegrable _ _)
  have wz : w 0 = 1 := by simp [w,angleU,hp.normalized]
  have we : w (π/2) = ↑(p 1) := by simp [w,angleU]
  have lhs : (fun θ => w θ * dg' θ) = (fun θ => -(2 * (π : ℂ) * H) *
      ((angWeight H 1 p θ : ℂ) * v θ)) := by
    funext θ
    simp only [w,dg',angWeight,pow_one,Complex.ofReal_mul]
    ring
  rw [we,wz,one_mul,lhs,intervalIntegral.integral_const_mul,neg_mul] at h
  unfold angular remainder
  unfold dw at h
  linear_combination -h

theorem four_mirror (H : ℝ) {g v : ℝ → ℂ} (hv : Continuous v)
    (dg : ∀ θ, HasDerivAt g ((-2 * (π : ℂ) * H) * chord H θ * v θ) θ) :
    2 * (π : ℂ) * H * angular H 1 (fun _ => 1) v = g 0 - g (π/2) := by
  simpa [remainder] using four_identity H Generated.one hv dg

theorem four_bound (H : ℝ) {p : ℝ → ℝ} (hp : Generated p)
    {g v : ℝ → ℂ} (hv : Continuous v)
    (dg : ∀ θ, HasDerivAt g ((-2 * (π : ℂ) * H) * chord H θ * v θ) θ)
    {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1, |deriv p u| ≤ M)
    (hg : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), |sin θ| * ‖g θ‖ ≤ B) :
    ‖2 * (π : ℂ) * H * angular H 1 p v - g 0‖ ≤ (|p 1| + M * π) * B := by
  have h0 : (0:ℝ) ≤ π/2 := by positivity
  have ht : ‖g (π/2)‖ ≤ B := by simpa using hg (π/2) ⟨h0,le_rfl⟩
  have hr : ‖∫ θ in (0:ℝ)..π/2, remainder p g θ‖ ≤ 2*M*B * |π/2-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [Set.uIoc_of_le h0] at hθ
    have h1 := hg θ ⟨hθ.1.le,hθ.2⟩
    have h2 := hd (angleU θ) ⟨sq_nonneg _,by unfold angleU; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]⟩
    rw [remainder,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ = 2 * |deriv p (angleU θ)| * (|sin θ| * ‖g θ‖) * |cos θ| := by ring
      _ ≤ 2 * M * B * 1 := by gcongr; exact Real.abs_cos_le_one θ
      _ = _ := mul_one _
  rw [sub_zero, abs_of_nonneg h0] at hr
  rw [four_identity H hp hv dg, show ∀ x y z : ℂ, x-y+z-x = -y+z from by intros; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (p 1))]

end Rotating
