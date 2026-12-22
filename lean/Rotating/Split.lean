import Rotating.Oscillation

noncomputable section
namespace Rotating
open Real Set Filter MeasureTheory

/-- Compare the spherical integral with the planar integral truncated at
t = H. The phase primitive E controls the bulk. Its derivative need not
be small at the cutoff. -/
theorem three_compare {p : ℝ → ℝ} (hp : Generated p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H B : ℝ), 1 ≤ H → 0 ≤ B →
    ∀ E V : ℝ → ℂ, Continuous V → (∀ θ, ‖E θ‖ ≤ B) →
      (∀ θ, HasDerivAt E ((chord H θ : ℂ) * V θ) θ) →
      (∀ θ, |sin θ| * ‖V θ‖ ≤ B) →
    ‖∫ θ in (0:ℝ)..π/2, (↑(p (angleU θ) - cos θ) : ℂ) * V θ‖ ≤ C * B / √H := by
  obtain ⟨q,dq,M,hm,hc,hq⟩ := hp.factor
  refine ⟨(3+π/2)*M,by positivity,?_⟩
  intro H B hH hB E V hv he hd hV
  have h0 : 0 < H := by linarith
  have h1 : 1 ≤ √H := by simpa using sqrt_le_sqrt hH
  have h2 : 0 < √H := by positivity
  let b := π/2 - π/2/√H
  have hb : 0 ≤ b := sub_nonneg.mpr (div_le_self (by positivity) h1)
  have hb' : b < π/2 := sub_lt_self _ (by positivity)
  have hb'' : 1 / √H ≤ cos b := by
    apply le_trans _ (one_sub_mul_le_cos hb hb'.le)
    unfold b
    field_simp
    linarith
  have hcb : 0 < cos b := lt_of_lt_of_le (by positivity) hb''
  let f := fun θ => (↑(p (angleU θ) - cos θ) : ℂ) * V θ
  have hf : Continuous f := by
    have hpc := (hp.smooth 1).continuous
    unfold f angleU
    fun_prop
  have hr := prefix_bound hb hb' hm.le hB
    (show Continuous (fun θ => (chord H θ : ℂ) * V θ) by unfold chord; fun_prop)
    hd he hc (fun θ hθ => ⟨(hq θ hθ).1,(hq θ hθ).2.1,(hq θ hθ).2.2.1⟩)
  have hEq : (∫ θ in (0:ℝ)..b, (↑(q θ * tan θ) : ℂ) * ((chord H θ : ℂ) * V θ)) =
      H * ∫ θ in (0:ℝ)..b, f θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hb] at hθ
    have ht : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2.trans_lt hb'⟩
    have hx : q θ * tan θ * chord H θ = H * (p (angleU θ) - cos θ) := by
      rw [(hq θ ⟨hθ.1,hθ.2.trans hb'.le⟩).2.2.2,tan_eq_sin_div_cos]
      unfold chord
      field_simp
    dsimp only [f]
    rw [← mul_assoc,← Complex.ofReal_mul,hx,Complex.ofReal_mul,mul_assoc]
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] at hr
  have hx : ‖∫ θ in (0:ℝ)..b, f θ‖ ≤ 3*M*B / √H := by
    apply le_of_mul_le_mul_left _ h0
    apply hr.trans
    calc
      _ ≤ 3*M*B / (1 / √H) := by gcongr
      _ = _ := by field_simp; rw [sq_sqrt h0.le]
  have hy : ‖∫ θ in b..π/2, f θ‖ ≤ M*B * |π/2-b| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [uIoc_of_le hb'.le] at hθ
    obtain ⟨_,hM,_,hw⟩ := hq θ ⟨hb.trans hθ.1.le,hθ.2⟩
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hw,abs_mul,abs_pow]
    calc
      _ = |q θ| * |sin θ| * (|sin θ| * ‖V θ‖) := by ring
      _ ≤ M * 1 * B := by gcongr; exact abs_sin_le_one _; exact hV θ
      _ = _ := by ring
  rw [abs_of_pos (sub_pos.mpr hb'),show π/2-b=π/2/√H by unfold b; ring] at hy
  change ‖∫ θ in (0:ℝ)..π/2, f θ‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b (π/2))]
  apply (norm_add_le _ _).trans
  exact (add_le_add hx hy).trans (le_of_eq (by ring))

end Rotating
