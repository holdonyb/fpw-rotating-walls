import LineID
noncomputable section
namespace Rotating.Line
open Filter Topology Real Set MeasureTheory
variable {D U t : ℝ} {A : ℂ}

def s (t : ℝ) := t/(R t+1)
def residual (A : ℂ) (D t : ℝ) := E A D t / (R t * ((R t:ℂ)+1))
def edge (A : ℂ) (D t : ℝ) := y A D t / ((R t:ℂ)+1)

theorem sder (t : ℝ) : HasDerivAt s (1/(R t*(R t+1))) t := by
  have h := Rpos t
  convert! (hasDerivAt_id' t).div ((rder t).add_const 1) (by positivity) using 1
  field_simp
  have he : (R t)^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  nlinarith

theorem edge_der (A : ℂ) (D t : ℝ) :
    HasDerivAt (edge A D) (Complex.I * D * w A D t - j A D t - residual A D t) t := by
  have h : (R t:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show R t+1 ≠ 0 by have := Rpos t; positivity)
  convert! (yder A D t).div ((rder t).ofReal_comp.add_const 1) h using 1
  simp only [w,residual,j,y,Complex.ofReal_div]
  have := Rnz t
  field_simp
  linear_combination -(E A D t * R t) * Rsq t

theorem radiation (A : ℂ) (D : ℝ) (hu : 0 < U) :
    ‖J A U D - Complex.I * D * W A U D‖ ≤ 2 * ‖A‖ := by
  have hp (t : ℝ) : (R t:ℂ)+1 ≠ 0 := by
    exact_mod_cast (show R t+1 ≠ 0 by have := Rpos t; positivity)
  have hE : Continuous (E A D) := (Ec A).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (residual A D) := hE.div (by fun_prop)
    (fun t => mul_ne_zero (Rnz t) (hp t))
  have hw : Continuous (fun t => Complex.I * D * w A D t) := continuous_const.mul (wc' _ _)
  have h1 := hw.intervalIntegrable (μ := volume) 0 U
  have h2 := (jc' A D).intervalIntegrable (μ := volume) 0 U
  have h3 := hc.intervalIntegrable (μ := volume) 0 U
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := edge A D) (fun t _ => edge_der A D t) ((h1.sub h2).sub h3)
  rw [intervalIntegral.integral_sub (h1.sub h2) h3,intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, show edge A D 0 = 0 by simp [edge,y],sub_zero] at he
  have hr := Rpos U
  have hs : s U ≤ 1 := (div_le_one (by positivity : 0 < R U + 1)).mpr
    (by linarith [Rge U])
  have hn : ‖edge A D U‖ ≤ ‖A‖ := by
    rw [edge,y,norm_div,norm_div,norm_mul,enorm,← Complex.ofReal_one,
      ← Complex.ofReal_add]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hr,
      abs_of_pos (show 0 < R U + 1 by positivity)]
    rw [div_le_iff₀ (by positivity),div_le_iff₀ hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Rge U]) (norm_nonneg _)
  have hb : ‖∫ t in (0:ℝ)..U, residual A D t‖ ≤ ‖A‖ := by
    have hi : IntervalIntegrable (fun t => 1/(R t*(R t+1))) volume 0 U :=
      (Continuous.div continuous_const (by fun_prop)
        (fun t => by have := Rpos t; positivity)).intervalIntegrable _ _
    have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := s) (fun t _ => sder t) hi
    apply (intervalIntegral.norm_integral_le_integral_norm hu.le).trans
    have eq (t : ℝ) : ‖residual A D t‖ = ‖A‖ * (1/(R t*(R t+1))) := by
      rw [residual,norm_div,enorm,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by have := Rpos t; positivity)]
      ring
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,he',show s 0 = 0 by simp [s],sub_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) hs
  unfold W J
  rw [norm_sub_rev,← sub_add_cancel (Complex.I * D * (∫ t in (0:ℝ)..U, w A D t) -
    ∫ t in (0:ℝ)..U, j A D t) (∫ t in (0:ℝ)..U, residual A D t),he,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hn hb)

end Rotating.Line
#print axioms Rotating.Line.radiation