import Rotating.RadialKernel
noncomputable section
namespace Rotating
open Real Set Filter MeasureTheory Topology

theorem line_tail {H T B : ℝ} (hh : 0 < H) (ht : H ≤ T) (hb : 0 ≤ B)
    {E V : ℝ → ℂ} (hv : Continuous V) (he : ∀ t, ‖E t‖ ≤ B)
    (hd : ∀ t : ℝ, HasDerivAt E ((t:ℂ) * V t) t) :
    ‖∫ t in H..T, V t‖ ≤ 3*B/H := by
  let w := fun t : ℝ => (↑(1/t) : ℂ)
  let dw := fun t : ℝ => (↑(-(1/t^2 : ℝ)) : ℂ)
  have hp (t : ℝ) (h : t ∈ uIcc H T) : 0 < t := by
    rw [uIcc_of_le ht] at h
    exact hh.trans_le h.1
  have hw (t : ℝ) (h : t ∈ uIcc H T) : HasDerivAt (fun x => 1/x) (-(1/t^2)) t := by
    simpa only [zero_mul,one_mul,zero_sub,neg_div] using!
      (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) (hp t h).ne'
  have hc : ContinuousOn (fun t => 1/t^2) (uIcc H T) :=
    continuousOn_const.div (by fun_prop) fun t h => pow_ne_zero _ (hp t h).ne'
  have hdc : ContinuousOn dw (uIcc H T) := Complex.continuous_ofReal.comp_continuousOn hc.neg
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := H) (b := T) (u := w) (v := E) (u' := dw) (v' := fun t => (t:ℂ)*V t)
    (fun t h => (hw t h).ofReal_comp.hasDerivWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    hdc.intervalIntegrable ((show Continuous (fun t : ℝ => (t:ℂ)*V t) by fun_prop).intervalIntegrable _ _)
  have hrest : ‖∫ t in H..T, dw t * E t‖ ≤ B/H := by
    have hi' : IntervalIntegrable (fun t => 1/t^2) volume H T := hc.intervalIntegrable
    have hmain : (∫ t in H..T, 1/t^2) = 1/H - 1/T := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hw hi'.neg
      rw [intervalIntegral.integral_neg] at h
      linarith
    have hpt (t : ℝ) (_ : t ∈ Ioc H T) : ‖dw t * E t‖ ≤ B * (1/t^2) := by
      unfold dw
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity :
        0 ≤ 1/t^2),mul_comm]
      gcongr
      exact he t
    refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hpt)
      (hi'.const_mul B)).trans ?_
    rw [intervalIntegral.integral_const_mul,hmain,mul_sub,mul_one_div]
    have := hh.trans_le ht
    exact sub_le_self _ (by positivity)
  have hx : (∫ t in H..T, V t) = ∫ t in H..T, w t * ((t:ℂ)*V t) := by
    apply intervalIntegral.integral_congr
    intro t h
    dsimp only [w]
    rw [← mul_assoc,← Complex.ofReal_mul,one_div,inv_mul_cancel₀ (hp t h).ne',
      Complex.ofReal_one,one_mul]
  have hend (t : ℝ) (h : H ≤ t) : ‖w t * E t‖ ≤ B/H := by
    have := hh.trans_le h
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/t),
      mul_comm,mul_one_div]
    gcongr
    exact he t
  rw [hx,hi]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hrest).trans
  apply (add_le_add (add_le_add (hend T ht) (hend H le_rfl)) le_rfl).trans
  exact le_of_eq (by ring)

end Rotating
