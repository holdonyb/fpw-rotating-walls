import LineID

noncomputable section
namespace Rotating.Line
open FPW Filter Topology Real Set MeasureTheory
variable {D U t : ℝ} {A : ℂ}

def F (A : ℂ) (D : ℝ) := if h : 0 < D then (line_exists A h).choose else 0
theorem Flim (A : ℂ) (hd : 0 < D) : Tendsto (lineCut A D) atTop (𝓝 (F A D)) := by
  rw [F,dif_pos hd]
  exact (line_exists A hd).choose_spec

theorem Wlim (A : ℂ) (hd : 0 < D) :
    Tendsto (fun U => W A U D) atTop (𝓝 (F A D)) := by
  apply ((Flim A hd).comp (tendsto_id.const_mul_atTop hd)).congr'
  exact Eventually.of_forall fun U => (eq_cut A hd U).symm

theorem grad_bound (A : ℂ) (hu : 0 < U) (hd : 0 ≤ D) :
    ‖-(D:ℂ) * W A U D - -(D:ℂ) * F A D‖ ≤ 3 * ‖A‖ / U := by
  rcases hd.eq_or_lt with h|h
  · subst D; simp; positivity
  rw [← mul_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,eq_cut A h]
  apply (mul_le_mul_of_nonneg_left (line_bound h (mul_pos h hu) (Flim A h)) h.le).trans
  exact le_of_eq (by field_simp)

theorem uniform_grad (A : ℂ) :
    TendstoUniformlyOn (fun U d : ℝ => -(d:ℂ) * W A U d)
      (fun d : ℝ => -(d:ℂ) * F A d) atTop (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun U : ℝ => 3*‖A‖/U) atTop (𝓝 0)).eventually
      (gt_mem_nhds he)] with U hu h
  intro d hd
  rw [dist_comm,dist_eq_norm]
  exact (grad_bound A hu hd).trans_lt h

theorem Jzero (A : ℂ) (U : ℝ) : J A U 0 = -A * (U:ℂ) / R U := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := y A 0) (a := 0) (b := U) (fun t _ => yder A 0 t)
    (by simp only [Complex.ofReal_zero,zero_mul,zero_sub]; exact (jc' A 0).neg.intervalIntegrable _ _)
  simp only [Complex.ofReal_zero,zero_mul,zero_sub,intervalIntegral.integral_neg,
    show y A 0 0 = 0 by simp [y],sub_zero] at h
  change -J A U 0 = _ at h
  rw [neg_eq_iff_eq_neg.mp h]
  simp [y,E,cisR,neg_div]

theorem ratio (hu : 0 < U) : |U/R U - 1| ≤ 1/U := by
  have h := Rpos U
  have hi : R U ≤ U+1 := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one h).mpr (Rge U)))]
  field_simp
  nlinarith [Rge U]

theorem Jzero_lim (A : ℂ) : Tendsto (fun U => J A U 0) atTop (𝓝 (-A)) := by
  have h : Tendsto (fun U => U / R U) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun U : ℝ => 1/U) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using ratio hu
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_mul (-A)
  simpa only [Function.comp_def,Jzero,mul_div_assoc,Complex.ofReal_div,Complex.ofReal_one,mul_one] using ht

theorem Jdiff (A : ℂ) {U V : ℝ} (hu : 0 < U) (hv : 0 < V) (hd : 0 ≤ D) :
    ‖J A U D - J A V D‖ ≤ ‖J A U 0 - J A V 0‖ + (3*‖A‖/U + 3*‖A‖/V) * D := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := D)
    (fun x _ => ((Jder A U x).sub (Jder A V x)).hasDerivWithinAt)
    (C := 3*‖A‖/U + 3*‖A‖/V)
    (fun x hx => (norm_sub_le_norm_sub_add_norm_sub _ (-(x:ℂ) * F A x) _).trans
      (add_le_add (grad_bound A hu hx.1) (by rw [norm_sub_rev];exact grad_bound A hv hx.1)))
    D ⟨hd,le_rfl⟩
  rw [sub_zero] at h
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h le_rfl)

theorem J_exists (A : ℂ) (hd : 0 ≤ D) :
    ∃ b, Tendsto (fun U => J A U D) atTop (𝓝 b) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  let g := fun U : ℝ => ‖J A U 0 - -A‖ + 3 * ‖A‖ / U * D
  have ht : Tendsto g atTop (𝓝 0) := by
    have h := ((Jzero_lim A).sub_const (-A)).norm.add
      ((tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun U : ℝ => 3*‖A‖/U) atTop (𝓝 0)).mul_const D)
    simpa [g] using h
  let s := {U : ℝ | 0 < U ∧ g U < ε/2}
  have hs : s ∈ (atTop : Filter ℝ) := (eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨(fun U => J A U D) '' s,image_mem_map hs,?_⟩
  rintro _ ⟨U,hu,rfl⟩ _ ⟨V,hv,rfl⟩
  rw [dist_eq_norm]
  apply (Jdiff A hu.1 hv.1 hd).trans_lt
  have h := norm_sub_le_norm_sub_add_norm_sub (J A U 0) (-A) (J A V 0)
  rw [norm_sub_rev (-A)] at h
  have h1 := hu.2
  have h2 := hv.2
  unfold g at h1 h2
  linarith

end Rotating.Line
#print axioms Rotating.Line.J_exists