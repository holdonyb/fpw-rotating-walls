import Rotating.RadialKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace Rotating
open Real Set Filter

theorem Generated.divide {p : ℝ → ℝ} (hp : Generated p) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ ∀ u, p u = 1 + u * q u := by
  induction hp with
  | one => exact ⟨fun _ => 0,contDiff_const,by simp⟩
  | @next p m hp ih =>
    obtain ⟨q,hq,he⟩ := ih
    have hd : ContDiff ℝ 1 p := by simpa using hp.smooth 1
    have hd' : ContDiff ℝ 1 (deriv p) := by
      apply ContDiff.deriv'
      exact_mod_cast hp.smooth 2
    refine ⟨fun u => q u - 2*p u + 2*(1-u)/(m:ℝ)*deriv p u,by fun_prop,?_⟩
    intro u
    unfold step
    linear_combination he u

def quadrant := Icc (0:ℝ) (π/2)

theorem Generated.factor {p : ℝ → ℝ} (hp : Generated p) :
    ∃ (q dq : ℝ → ℝ) (M : ℝ), 0 < M ∧ ContinuousOn dq quadrant ∧
    ∀ θ ∈ quadrant, HasDerivAt q (dq θ) θ ∧ |q θ| ≤ M ∧ |dq θ| ≤ M ∧
      p (angleU θ) - cos θ = q θ * sin θ ^ 2 := by
  obtain ⟨r,hr,he⟩ := hp.divide
  let q := fun θ => r (angleU θ) + 1 / (1 + cos θ)
  let dq := fun θ => deriv r (angleU θ) * (2 * sin θ * cos θ) + sin θ / (1 + cos θ)^2
  have hc (θ : ℝ) (hθ : θ ∈ quadrant) : 1 + cos θ ≠ 0 := by
    have h := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
    positivity
  have hq (θ : ℝ) (hθ : θ ∈ quadrant) : HasDerivAt q (dq θ) θ := by
    have hu : HasDerivAt angleU (2 * sin θ * cos θ) θ := by
      simpa [angleU] using! (Real.hasDerivAt_sin θ).pow 2
    have h1 := ((hr.differentiable one_ne_zero) _).hasDerivAt.comp θ hu
    have h2 := (hasDerivAt_const θ (1:ℝ)).div ((hasDerivAt_cos θ).const_add 1) (hc θ hθ)
    simpa only [zero_mul,one_mul,zero_sub,neg_neg] using! h1.add h2
  have hdc : ContinuousOn dq quadrant := by
    have hd := hr.continuous_deriv_one
    unfold dq angleU
    apply ContinuousOn.add
    · fun_prop
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun θ hθ => pow_ne_zero _ (hc θ hθ)
  have hqc : ContinuousOn q quadrant := fun θ hθ => (hq θ hθ).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  refine ⟨q,dq,|A|+|B|+1,by positivity,hdc,?_⟩
  intro θ hθ
  refine ⟨hq θ hθ,?_,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    linarith [hA θ hθ,le_abs_self A,abs_nonneg B]
  · rw [← Real.norm_eq_abs]
    linarith [hB θ hθ,le_abs_self B,abs_nonneg A]
  · rw [he]
    unfold q angleU
    have := hc θ hθ
    field_simp
    linear_combination -(sin_sq_add_cos_sq θ)

end Rotating
