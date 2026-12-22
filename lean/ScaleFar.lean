import ScaleLap
noncomputable section
namespace Rotating
open Filter Topology MeasureTheory
variable {n : ℕ} {k : ℝ} {s F : Wave n}

theorem dilation_ray (O : Ortho n) (k r : ℝ) (x : Point n) :
    dilation k O (r • x) = (k*r) • O x := by
  change k • O (r • x) = _
  rw [map_smul,mul_smul]

theorem weight_mul (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    weight n (k*r) = weight n k * weight n r := Real.mul_rpow hk.le hr.le

theorem weight_positive (n : ℕ) (hk : 0 < k) : 0 < weight n k := Real.rpow_pos_of_pos hk _

theorem outgoing_dilate (O : Ortho n) (hk : 0 < k) (hs : outgoing 1 s) :
    outgoing k (s ∘ dilation k O) := by
  intro ε hε
  have hw := weight_positive n hk
  obtain ⟨R,hR,h⟩ := hs (ε * weight n k / k) (by positivity)
  refine ⟨R/k,by positivity,?_⟩
  intro r hr e he
  have hr' := (div_le_iff₀' hk).mp hr
  have hpos : 0 < r := lt_of_lt_of_le (by positivity : 0 < R/k) hr
  have ha := h _ hr' (O e) (by rw [O.norm_map,he])
  rw [weight_mul hk hpos,Complex.ofReal_one,mul_one] at ha
  have hd : deriv (fun t : ℝ => (s ∘ dilation k O) (t • e)) r =
      (k:ℂ) * deriv (fun t : ℝ => s (t • O e)) (k*r) := by
    simp only [Function.comp_apply,dilation_ray]
    exact (deriv_comp_mul_left k (fun t : ℝ => s (t • O e)) r).trans Complex.real_smul
  rw [hd,Function.comp_apply,dilation_ray,mul_comm Complex.I (k:ℂ),mul_assoc (k:ℂ) Complex.I,
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
  apply (mul_lt_mul_iff_right₀ hw).mp
  linear_combination (lt_div_iff₀ hk).mp ha

def scaleFar (O : Ortho n) (k : ℝ) (F : Wave n) : Wave n :=
  fun e => F (O e) / (weight n k : ℂ)

theorem far_dilate (O : Ortho n) (hk : 0 < k) (hF : far 1 s F) :
    far k (s ∘ dilation k O) (scaleFar O k F) := by
  obtain ⟨C,R,hC,hR,h⟩ := hF
  have hw := weight_positive n hk
  refine ⟨C/(k*weight n k),R/k,by positivity,by positivity,?_⟩
  intro r hr e he
  have hr' := (div_le_iff₀' hk).mp hr
  have hpos : 0 < r := lt_of_lt_of_le (by positivity : 0 < R/k) hr
  have ha := h _ hr' (O e) (by rw [O.norm_map,he])
  rw [weight_mul hk hpos,Complex.ofReal_mul,Complex.ofReal_one,mul_one,Complex.ofReal_mul,
    ← mul_assoc (-Complex.I) (k:ℂ)] at ha
  rw [Function.comp_apply,dilation_ray,scaleFar]
  have hw' := Complex.ofReal_ne_zero.mpr hw.ne'
  let A := (weight n r : ℂ) * Complex.exp (-Complex.I * (k:ℂ) * r) * s ((k*r) • O e)
  have hb : ‖(weight n k : ℂ) * A - F (O e)‖ ≤ C/(k*r) := by
    simpa only [A,mul_assoc] using ha
  change ‖A - _‖ ≤ _
  rw [show A - F (O e) / (weight n k:ℂ) =
      ((weight n k:ℂ) * A - F (O e))/(weight n k:ℂ) by field_simp,
      norm_div,Complex.norm_real,Real.norm_of_nonneg hw.le]
  refine (div_le_div_of_nonneg_right hb hw.le).trans_eq ?_
  field_simp

end Rotating
#print axioms Rotating.outgoing_dilate
#print axioms Rotating.far_dilate
