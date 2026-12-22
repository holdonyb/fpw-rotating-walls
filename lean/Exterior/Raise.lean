import Exterior.Ladder

noncomputable section
namespace Rotating
open Real Filter Topology
variable {n : ℕ} {G D : ℝ → ℂ} {A c : ℂ} {B T r : ℝ}

theorem Profile.raise (h : Profile n G D A) (c : ℂ) :
    Profile (n+2) (nextG c D) (nextD c n G D) (c * Complex.I * A) := by
  obtain ⟨B,s⟩ := h.tail
  have hB := s.const
  have hbig : 2*B ≤ (2 + 2*n)*B := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hg := s.measurable
  have hd := s.measurableD
  refine ⟨⟨‖c‖ * ((2 + 2*n)*B),le_rfl,by positivity,?_,?_,?_,?_,?_,?_⟩,
    fun _ hr => (h.raise_deriv c hr).1,fun _ hr => (h.raise_deriv c hr).2⟩
  · unfold nextG
    fun_prop
  · unfold nextD
    fun_prop
  · intro r hr
    exact (h.raise_deriv c (by linarith)).1
  · intro r hr
    have h0 : 0 < r := by linarith
    rw [weight_raise n h0,nextG,norm_div,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos h0]
    calc
      _ = ‖c‖ * (weight n r * ‖D r‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((s.slope_bound hr).trans hbig) (norm_nonneg _)
  · intro r hr
    have h0 : 0 < r := by linarith
    have hw : 0 ≤ weight n r := by unfold weight; positivity
    have he : nextD c n G D r - Complex.I * nextG c D r =
        c * (-Complex.I * (D r - Complex.I * G r) - n * D r / r) / r := by
      unfold nextG nextD
      rw [show -Complex.I * (D r - Complex.I * G r) =
          -Complex.I * D r - G r by rw [mul_sub,neg_mul Complex.I (Complex.I * _),
            ← mul_assoc,Complex.I_mul_I];ring]
      ring
    rw [he,weight_raise n h0,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
    let X := D r - Complex.I * G r
    calc
      _ = ‖c‖ * (weight n r * ‖-Complex.I * X - n * D r / r‖) := by unfold X; field_simp
      _ ≤ ‖c‖ * (weight n r * (‖-Complex.I * X‖ + ‖(n:ℂ) * D r / r‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw) (norm_nonneg _)
      _ = ‖c‖ * (weight n r * ‖X‖ + n * (weight n r * ‖D r‖)/r) := by
        rw [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_div,norm_mul,
          Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0]
        ring
      _ ≤ ‖c‖ * (B/r + n*(2*B)/r) := by
        have h1 : weight n r * ‖X‖ ≤ B/r := s.slope r hr
        have h2 := s.slope_bound hr
        gcongr
      _ ≤ _ := by
        rw [← add_div,← mul_div_assoc]
        gcongr
        nlinarith
  · intro r hr
    have h0 : 0 < r := by linarith
    have hw : 0 ≤ weight n r := by unfold weight; positivity
    let z := (weight n r : ℂ) * cisR (-r)
    have hz : ‖z‖ = weight n r := by
      unfold z
      rw [norm_mul,cisNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    have he : (weight (n+2) r : ℂ) * cisR (-r) * nextG c D r - c * Complex.I * A =
        c * (z * (D r - Complex.I * G r) + Complex.I * (z * G r - A)) := by
      have := Complex.ofReal_ne_zero.mpr h0.ne'
      rw [weight_raise n h0,nextG,Complex.ofReal_mul]
      unfold z
      field_simp
      ring
    rw [he,norm_mul, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,norm_mul,Complex.norm_I,one_mul]
    apply (add_le_add (s.slope r hr) (s.expansion r hr)).trans
    rw [← add_div,← two_mul]
    exact div_le_div_of_nonneg_right hbig h0.le

end Rotating
