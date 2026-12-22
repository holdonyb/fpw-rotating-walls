import Rotating.Factor

noncomputable section
namespace Rotating
open Real Set Filter MeasureTheory

theorem prefix_bound {E dE : ℝ → ℂ} {q dq : ℝ → ℝ} {b M B : ℝ}
    (hb : 0 ≤ b) (hb' : b < π/2) (hm : 0 ≤ M) (hB : 0 ≤ B)
    (hc : Continuous dE) (hd : ∀ θ, HasDerivAt E (dE θ) θ)
    (he : ∀ θ, ‖E θ‖ ≤ B) (hdq : ContinuousOn dq quadrant)
    (hq : ∀ θ ∈ quadrant, HasDerivAt q (dq θ) θ ∧ |q θ| ≤ M ∧ |dq θ| ≤ M) :
    ‖∫ θ in (0:ℝ)..b, (↑(q θ * tan θ) : ℂ) * dE θ‖ ≤ 3*M*B / cos b := by
  let s := Icc (0:ℝ) b
  have hs : s ⊆ quadrant := Icc_subset_Icc_right hb'.le
  have hp (θ : ℝ) (hθ : θ ∈ s) : 0 < cos θ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,pi_pos],hθ.2.trans_lt hb'⟩
  have hcb := hp b ⟨hb,le_rfl⟩
  let sec2 := fun θ => 1 / cos θ ^ 2
  let w := fun θ => (↑(q θ * tan θ) : ℂ)
  let dw := fun θ => (↑(dq θ * tan θ + q θ * sec2 θ) : ℂ)
  have ht (θ : ℝ) (hθ : θ ∈ s) := hasDerivAt_tan (hp θ hθ).ne'
  have hw (θ : ℝ) (hθ : θ ∈ s) : HasDerivAt w (dw θ) θ :=
    (((hq θ (hs hθ)).1).mul (ht θ hθ)).ofReal_comp
  have hcs : ContinuousOn sec2 s :=
    continuousOn_const.div (by fun_prop) fun θ hθ => pow_ne_zero _ (hp θ hθ).ne'
  have hcw : ContinuousOn dw s := by
    have ht' : ContinuousOn tan s := fun θ hθ => (ht θ hθ).continuousAt.continuousWithinAt
    have hq' : ContinuousOn q s := fun θ hθ => (hq θ (hs hθ)).1.continuousAt.continuousWithinAt
    exact Complex.continuous_ofReal.comp_continuousOn
      (((hdq.mono hs).mul ht').add (hq'.mul hcs))
  have hu : uIcc (0:ℝ) b = s := uIcc_of_le hb
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := (0:ℝ)) (b := b) (u := w) (v := E) (u' := dw) (v' := dE)
    (fun θ hθ => (hw θ (hu ▸ hθ)).hasDerivWithinAt) (fun θ _ => (hd θ).hasDerivWithinAt)
    ((hu.symm ▸ hcw : ContinuousOn dw (uIcc 0 b)).intervalIntegrable)
    (hc.intervalIntegrable _ _)
  have hsi : IntervalIntegrable sec2 volume 0 b :=
    (show ContinuousOn sec2 (uIcc 0 b) by rw [hu]; exact hcs).intervalIntegrable
  have hsec := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := tan) (fun θ hθ => ht θ (hu ▸ hθ)) hsi
  have ht1 (θ : ℝ) (hθ : θ ∈ s) : |tan θ| ≤ 1 / cos θ := by
    rw [tan_eq_sin_div_cos,abs_div,abs_of_pos (hp θ hθ)]
    gcongr
    · exact (hp θ hθ).le
    exact abs_sin_le_one _
  have hrest : ‖∫ θ in (0:ℝ)..b, dw θ * E θ‖ ≤ 2*M*B * tan b := by
    have hi' := hsi.const_mul (2*M*B)
    have hpt (θ : ℝ) (hθ : θ ∈ s) : ‖dw θ * E θ‖ ≤ 2*M*B * sec2 θ := by
      have ht2 : |tan θ| ≤ sec2 θ := by
        apply (ht1 θ hθ).trans
        exact one_div_le_one_div_of_le (sq_pos_of_pos (hp θ hθ))
          (by nlinarith [hp θ hθ,cos_le_one θ])
      have hz : 0 ≤ sec2 θ := ht2.trans' (abs_nonneg _)
      obtain ⟨_,h1,h2⟩ := hq θ (hs hθ)
      unfold dw
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hz]
      calc
        _ ≤ (M * sec2 θ + M * sec2 θ) * B := by gcongr; exact he θ
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hb
      (Eventually.of_forall fun θ hθ => hpt θ ⟨hθ.1.le,hθ.2⟩) hi').trans ?_
    rw [intervalIntegral.integral_const_mul,hsec,tan_zero,sub_zero]
  have hz : w 0 = 0 := by simp [w]
  rw [hi,hz,zero_mul,sub_zero]
  apply (norm_sub_le _ _).trans
  unfold w
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have htb := ht1 b ⟨hb,le_rfl⟩
  have hqb := (hq b (hs ⟨hb,le_rfl⟩)).2.1
  calc
    _ ≤ M * (1 / cos b) * B + 2*M*B * (1 / cos b) := by
      apply add_le_add
      · gcongr; exact he b
      exact hrest.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans htb) (by positivity))
    _ = _ := by ring
end Rotating
