import Rotating.Split
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace Rotating
open Real Set Filter

def ray (D t : ℝ) := √(D^2+t^2)
def spherical (A : ℂ) (r : ℝ) := A * Complex.exp (Complex.I * r) / r
def primitive (A : ℂ) (D t : ℝ) :=
  A * Complex.exp (Complex.I * ray D t) / Complex.I

theorem sphere_phase (A : ℂ) {D : ℝ} (hd : 0 < D) (t : ℝ) :
    HasDerivAt (primitive A D) ((t:ℂ) * spherical A (ray D t)) t := by
  have hr : 0 < ray D t := by unfold ray; positivity
  have hx : HasDerivAt (ray D) (t / ray D t) t := by
    have h := (((hasDerivAt_id' t).pow 2).const_add (D^2)).sqrt (show D^2 + t^2 ≠ 0 by positivity)
    convert! h using 1
    unfold ray
    norm_num
    ring
  have h := (((hx.ofReal_comp.const_mul Complex.I).cexp).const_mul A).div_const Complex.I
  convert! h using 1
  rw [Complex.ofReal_div]
  unfold spherical
  have := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

theorem sphere_norm (A : ℂ) (D t : ℝ) : ‖primitive A D t‖ = ‖A‖ := by
  simp [primitive,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]

theorem sphere_decay (A : ℂ) {D : ℝ} (hd : 0 < D) (t : ℝ) :
    |t| * ‖spherical A (ray D t)‖ ≤ ‖A‖ := by
  have hp : 0 < ray D t := by unfold ray; positivity
  have hb : |t| ≤ ray D t := by
    unfold ray
    rw [← Real.sqrt_sq_eq_abs]
    gcongr
    nlinarith
  simp only [spherical,norm_div,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm]
  gcongr

theorem sphere_cont (A : ℂ) {D : ℝ} (hd : 0 < D) :
    Continuous (fun t => spherical A (ray D t)) := by
  unfold spherical ray
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact fun t => Complex.ofReal_ne_zero.mpr (by positivity)

theorem sphere_compare {p : ℝ → ℝ} (hp : Generated p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℂ) (D H : ℝ), 0 < D → 1 ≤ H →
      ‖(H:ℂ) * angular H 0 p (fun θ => spherical A (separation D H θ)) -
        ∫ t in (0:ℝ)..H, spherical A (ray D t)‖ ≤ C * ‖A‖ / √H := by
  obtain ⟨C,hC,hcmp⟩ := three_compare hp
  refine ⟨C,hC,?_⟩
  intro A D H hd hh
  let t := fun θ => H * sin θ
  let W := fun x => spherical A (ray D x)
  let V := fun θ => (H:ℂ) * W (t θ)
  have ht (θ : ℝ) : HasDerivAt t (H * cos θ) θ := (hasDerivAt_sin θ).const_mul H
  have hW : Continuous W := sphere_cont A hd
  have hV : Continuous V := hW.comp (by unfold t; fun_prop) |>.const_mul _
  have hE (θ : ℝ) : HasDerivAt (primitive A D ∘ t) ((chord H θ : ℂ) * V θ) θ := by
    convert! (sphere_phase A hd (t θ)).scomp θ (ht θ) using 1
    rw [Complex.real_smul]
    unfold V W chord t
    push_cast
    ring
  have hB (θ : ℝ) : |sin θ| * ‖V θ‖ ≤ ‖A‖ := by
    unfold V
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc,mul_comm _ |H|,← abs_mul]
    exact sphere_decay A hd (t θ)
  have h := hcmp H ‖A‖ hh (norm_nonneg _) _ V hV (fun θ => (sphere_norm A D (t θ)).le) hE hB
  have subst := intervalIntegral.integral_deriv_smul_comp
    (a := 0) (b := π/2) (f' := fun θ => H * cos θ)
    (fun θ _ => ht θ) (by fun_prop) hW
  rw [show t 0 = 0 by simp [t],show t (π/2) = H by simp [t]] at subst
  have hp' := (hp.smooth 1).continuous
  have h1 : Continuous (fun θ => (↑(p (angleU θ)) : ℂ) * V θ) := by unfold angleU; fun_prop
  have h2 : Continuous (fun θ => (cos θ : ℂ) * V θ) := by fun_prop
  simp only [Complex.ofReal_sub,sub_mul] at h
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at h
  convert! h using 2
  congr 1
  · rw [angular,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    have he : separation D H θ = ray D (t θ) := by simp [separation,angleU,ray,t,mul_pow]
    simp only [angWeight,pow_zero,one_mul,V,W,he]
    ring
  · rw [← subst]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [Complex.real_smul,Function.comp_apply,V,Complex.ofReal_mul]
    ring

end Rotating
