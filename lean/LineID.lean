import Checked
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
namespace Rotating.Line
open FPW Filter Topology Real Set MeasureTheory
variable {D U t : ℝ} {A : ℂ}

def R (t : ℝ) := √(1+t^2)
def E (A : ℂ) (D t : ℝ) := A * cisR (D * R t)
def w (A : ℂ) (D t : ℝ) := E A D t / R t
def j (A : ℂ) (D t : ℝ) :=
  E A D t * (Complex.I * D / (R t : ℂ)^2 - 1 / (R t : ℂ)^3)
def W (A : ℂ) (U D : ℝ) := ∫ t in (0:ℝ)..U, w A D t
def J (A : ℂ) (U D : ℝ) := ∫ t in (0:ℝ)..U, j A D t

theorem Rpos (t : ℝ) : 0 < R t := by unfold R; positivity
theorem Rone (t : ℝ) : 1 ≤ R t := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
theorem Rge (t : ℝ) : t ≤ R t := Real.le_sqrt_of_sq_le (by linarith)
theorem Rsq (t : ℝ) : (R t : ℂ)^2 = 1 + (t:ℂ)^2 := by
  rw [← Complex.ofReal_pow,R,sq_sqrt (by positivity)]; push_cast; rfl
theorem Rnz (t : ℝ) : (R t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Rpos t).ne'
@[fun_prop] theorem Rc : Continuous R := by unfold R;fun_prop
@[fun_prop] theorem Ec (A : ℂ) : Continuous (fun p : ℝ × ℝ => E A p.1 p.2) := by
  unfold E cisR;fun_prop
@[fun_prop] theorem wc (A : ℂ) : Continuous (fun p : ℝ × ℝ => w A p.1 p.2) :=
  (Ec A).div (by fun_prop) (fun _ => Rnz _)
@[fun_prop] theorem jc (A : ℂ) : Continuous (fun p : ℝ × ℝ => j A p.1 p.2) := by
  apply (Ec A).mul
  exact (Continuous.div (by fun_prop) (by fun_prop) (fun _ => pow_ne_zero 2 (Rnz _))).sub
    (Continuous.div continuous_const (by fun_prop) (fun _ => pow_ne_zero 3 (Rnz _)))

theorem wc' (A : ℂ) (D : ℝ) : Continuous (w A D) :=
  (wc A).comp (continuous_const.prodMk continuous_id)
theorem jc' (A : ℂ) (D : ℝ) : Continuous (j A D) :=
  (jc A).comp (continuous_const.prodMk continuous_id)
theorem enorm (A : ℂ) (D t : ℝ) : ‖E A D t‖ = ‖A‖ := by simp [E]
theorem rder (t : ℝ) : HasDerivAt R (t/R t) t := by
  convert! (((hasDerivAt_id' t).pow 2).const_add 1).sqrt (show 1+t^2 ≠ 0 by positivity) using 1
  unfold R; norm_num; ring

theorem eD (A : ℂ) (D t : ℝ) :
    HasDerivAt (fun d => E A d t) (E A D t * (Complex.I * R t)) D := by
  convert! (((((hasDerivAt_id' D).mul_const (R t)).ofReal_comp.const_mul Complex.I).cexp).const_mul A)
    using 1
  simp [E,cisR,mul_assoc]

theorem et (A : ℂ) (D t : ℝ) :
    HasDerivAt (E A D) (E A D t * (Complex.I * D * (t:ℂ) / R t)) t := by
  convert! ((((rder t).const_mul D).ofReal_comp.const_mul Complex.I).cexp.const_mul A) using 1
  simp only [E,cisR,Complex.ofReal_mul,Complex.ofReal_div]
  ring

theorem cut_der {u v : ℝ → ℝ → ℂ}
    (hc : ∀ d, Continuous (u d)) (hv : Continuous (fun p : ℝ × ℝ => v p.1 p.2))
    (hd : ∀ d t, HasDerivAt (fun r => u r t) (v d t) d) (U D : ℝ) :
    HasDerivAt (fun d => ∫ t in (0:ℝ)..U, u d t) (∫ t in (0:ℝ)..U, v D t) D := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := D-1) (b := D+1) |>.prod
    (isCompact_uIcc (a := (0:ℝ)) (b := U))).exists_bound_of_continuousOn hv.continuousOn
  have hS : Icc (D-1) (D+1) ∈ 𝓝 D := Icc_mem_nhds (by linarith) (by linarith)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := u)
    (F' := v) (bound := fun _ => C) hS
    (Eventually.of_forall fun d => (hc d).aestronglyMeasurable) ((hc D).intervalIntegrable _ _)
    ((hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht d hd => h (d,t) ⟨hd,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t _ d _ => hd d t)).2

theorem Jder (A : ℂ) (U D : ℝ) :
    HasDerivAt (J A U) (-(D:ℂ) * W A U D) D := by
  unfold W
  rw [← intervalIntegral.integral_const_mul]
  refine cut_der (jc' A) (v := fun d t => -(d:ℂ) * w A d t)
    (Continuous.mul (by fun_prop) (wc A)) ?_ U D
  intro d t
  have h := ((hasDerivAt_id' d).ofReal_comp.const_mul Complex.I).div_const ((R t:ℂ)^2)
  convert! (eD A d t).mul (h.sub_const (1/(R t:ℂ)^3)) using 1
  unfold w
  rw [Complex.ofReal_one]
  have := Rnz t
  field_simp
  linear_combination -(E A d t * d * (R t:ℂ)) * Complex.I_sq


theorem eq_cut (A : ℂ) (hd : 0 < D) (U : ℝ) : W A U D = lineCut A D (D*U) := by
  have h (t : ℝ) : w A D t = D • spherical A (ray D (D*t)) := by
    have he : ray D (D*t) = D*R t := by
      rw [ray,show D^2+(D*t)^2 = D^2*(1+t^2) by ring,Real.sqrt_mul (sq_nonneg _),sqrt_sq hd.le]; rfl
    rw [he,w,E,cisR,spherical,Complex.real_smul,Complex.ofReal_mul]
    have := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp
  unfold W lineCut
  simp_rw [h]
  rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left
    (fun t => spherical A (ray D t)),mul_zero]

def y (A : ℂ) (D t : ℝ) := E A D t * t / R t

theorem yder (A : ℂ) (D t : ℝ) :
    HasDerivAt (y A D) ((D:ℂ) * (Complex.I * E A D t) - j A D t) t := by
  convert! (((et A D t).mul (hasDerivAt_id' t).ofReal_comp).div (rder t).ofReal_comp (Rnz t)) using 1
  rw [j,Complex.ofReal_div,Complex.ofReal_one]
  have := Rnz t
  field_simp
  simp only [Pi.mul_apply]
  linear_combination E A D t * (Complex.I * D * (R t:ℂ) - 1) * Rsq t

theorem Wder (A : ℂ) (U : ℝ) (hd : 0 < D) :
    HasDerivAt (W A U) ((J A U D + y A D U) / D) D := by
  have hc : Continuous (fun p : ℝ × ℝ => Complex.I * E A p.1 p.2) :=
    continuous_const.mul (Ec A)
  have h1 : Continuous (fun t => Complex.I * E A D t) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := y A D) (a := 0) (b := U) (fun t _ => yder A D t)
    (((continuous_const.mul h1).sub (jc' A D)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (f := fun t => (D:ℂ) * (Complex.I * E A D t)) ((continuous_const.mul h1).intervalIntegrable _ _)
    ((jc' A D).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    show y A D 0 = 0 by simp [y],sub_zero] at he
  have hr := Complex.ofReal_ne_zero.mpr hd.ne'
  have ht : (J A U D + y A D U) / D = ∫ t in (0:ℝ)..U, Complex.I * E A D t := by
    rw [div_eq_iff hr,← he,J]; ring
  rw [ht]
  apply cut_der (wc' A) (v := fun d t => Complex.I * E A d t) hc _ U D
  intro d t
  convert! (eD A d t).div_const (R t:ℂ) using 1
  have := Rnz t
  field_simp

end Rotating.Line
#print axioms Rotating.Line.Wder