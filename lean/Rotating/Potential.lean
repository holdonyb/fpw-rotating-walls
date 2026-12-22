import FPW.StripInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The perturbation of the strip coefficient after factoring out R⁻².
No loss of width is involved in this estimate. -/
noncomputable section
namespace Rotating
open Filter Topology
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def curvature (n : ℕ) (p : ℝ × A) : A :=
  ((((n : ℝ) - 2) * (n - 4)) / 4) •
    (Ring.inverse (1 + p.1 • p.2)) ^ 2

theorem curvature_analytic (n : ℕ) (y : A) :
    AnalyticAt ℝ (curvature (A := A) n) (0,y) := by
  have ha : AnalyticAt ℝ (fun p : ℝ × A => 1 + p.1 • p.2) (0,y) := by fun_prop
  have hi : AnalyticAt ℝ (Ring.inverse : A → A) (1 + (0 : ℝ) • y) := by
    rw [zero_smul,add_zero]
    exact analyticAt_inverse (𝕜 := ℝ) (1 : Aˣ)
  have hx : AnalyticAt ℝ (fun p : ℝ × A => Ring.inverse (1+p.1 • p.2)) (0,y) := AnalyticAt.comp (g := (Ring.inverse : A → A)) (f := fun p : ℝ × A => 1 + p.1 • p.2) hi ha
  unfold curvature
  simp only [pow_two]
  exact (analyticAt_const (v := (((n : ℝ) - 2) * (n - 4)) / 4)).smul (hx.mul hx)

theorem curvature_bound (n : ℕ) (y : A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × A in 𝓝 (0,y),
      ‖p.1^2 • curvature n p‖ ≤ p.1^2 * C ∧
      ‖fderiv ℝ (fun z : A => p.1^2 • curvature n (p.1,z)) p.2‖ ≤ p.1^2 * C := by
  let F := curvature (A := A) n
  have ha : AnalyticAt ℝ F (0,y) := curvature_analytic n y
  have hd : ContinuousAt (fderiv ℝ F) (0,y) := ha.fderiv.continuousAt
  let C := ‖F (0,y)‖ + ‖fderiv ℝ F (0,y)‖ + 1
  have h1 : ‖F (0,y)‖ < C := by unfold C; linarith [norm_nonneg (fderiv ℝ F (0,y))]
  have h2 : ‖fderiv ℝ F (0,y)‖ < C := by unfold C; linarith [norm_nonneg (F (0,y))]
  refine ⟨C,lt_of_le_of_lt (norm_nonneg _) h1,?_⟩
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.norm.eventually_lt_const h1,
    hd.norm.eventually_lt_const h2] with p hp hv hw
  have hin : HasFDerivAt (fun z : A => (p.1,z)) (ContinuousLinearMap.inr ℝ ℝ A) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have he := ((hp.hasStrictFDerivAt.hasFDerivAt.comp p.2 hin).const_smul (p.1^2)).fderiv
  have hnorm : ‖ContinuousLinearMap.inr ℝ ℝ A‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  constructor
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg p.1)]
    exact mul_le_mul_of_nonneg_left hv.le (sq_nonneg _)
  · change ‖fderiv ℝ (p.1^2 • (F ∘ fun a => (p.1,a))) p.2‖ ≤ _
    rw [he, norm_smul, Real.norm_of_nonneg (sq_nonneg p.1)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hnorm).trans hw.le

end Rotating



