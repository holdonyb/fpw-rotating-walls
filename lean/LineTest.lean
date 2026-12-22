import Rotating.Rate

/-! A separate test of the planar line representation. No special
functions or asymptotic assumptions are needed for convergence or decay. -/
noncomputable section
namespace Rotating
open Filter Topology Real Set

theorem line_exists (A : ℂ) {D : ℝ} (hd : 0 < D) :
    ∃ F : ℂ, Tendsto (lineCut A D) atTop (𝓝 F) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  let L := 3 * ‖A‖ / ε + 1
  have hL : 0 < L := by unfold L; positivity
  have bound (H T : ℝ) (hl : L ≤ H) (ht : H ≤ T) :
      dist (lineCut A D H) (lineCut A D T) < ε := by
    have hh := hL.trans_le hl
    have hv := sphere_cont A hd
    have h := line_tail hh ht (norm_nonneg A) hv (fun t => (sphere_norm A D t).le)
      (sphere_phase A hd)
    rw [dist_comm,dist_eq_norm]
    dsimp only [lineCut]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hv.intervalIntegrable 0 H) (hv.intervalIntegrable H T),add_sub_cancel_left]
    apply lt_of_le_of_lt h
    rw [div_lt_iff₀ hh,mul_comm ε H]
    exact (div_lt_iff₀ hε).mp ((lt_add_one _).trans_le hl)
  refine ⟨lineCut A D '' Ici L, image_mem_map (Ici_mem_atTop _),?_⟩
  rintro _ ⟨H,hH,rfl⟩ _ ⟨T,hT,rfl⟩
  rcases le_total H T with h | h
  · exact bound H T hH h
  · rw [dist_comm]
    exact bound T H hT h

theorem line_decay {A F : ℂ} {D : ℝ} (hd : 0 < D)
    (hf : Tendsto (lineCut A D) atTop (𝓝 F)) :
    √D * ‖F‖ ≤ 4 * ‖A‖ := by
  have ht := line_bound hd (Real.sqrt_pos_of_pos hd) hf
  have hp : ‖lineCut A D (√D)‖ ≤ ‖A‖ / D * |√D-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    have hb : D ≤ ray D t := by
      calc
        _ = √(D ^ 2) := (Real.sqrt_sq hd.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    simp only [spherical,norm_div,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd.trans_le hb)]
    gcongr
  rw [sub_zero,abs_of_pos (Real.sqrt_pos_of_pos hd)] at hp
  have h := (norm_le_norm_sub_add F (lineCut A D (√D)))
  rw [norm_sub_rev] at h
  apply (mul_le_mul_of_nonneg_left (h.trans (add_le_add ht hp)) (Real.sqrt_nonneg D)).trans
  apply le_of_eq
  have hr := Real.sqrt_pos_of_pos hd
  field_simp
  nlinarith [congrArg (fun x => x * ‖A‖) (Real.sq_sqrt hd.le)]

/-- The scalar decay hypothesis of separated_rate follows from just
pointwise identification of the line integral. -/
theorem rate_from_line {a : ℕ → ℝ} {g : ℕ → ℝ → ℂ} (hr : RadialData a g)
    {lo hi : ℝ} (hl : 0 < lo) {A : ℂ} (h3 : g 3 = spherical A) (ha : a 3 = 2)
    (line : ∀ D : ℝ, 0 < D → Tendsto (lineCut A D) atTop (𝓝 (g 2 D / 2)))
    (n : ℕ) (hn : 3 ≤ n) :
    Rate a (sampled g) (g 2) lo hi n (fun _ => 1) := by
  refine separated_rate hr hl (B := 8 * ‖A‖ + 1) (by positivity) ?_ h3 ha
    (fun D hD => line D (hl.trans_le hD.1)) n hn
  intro r hr'
  have h := line_decay (hl.trans_le hr') (line r (hl.trans_le hr'))
  rw [norm_div,Complex.norm_ofNat,← mul_div_assoc] at h
  linarith

end Rotating

#print axioms Rotating.line_exists
#print axioms Rotating.line_decay
#print axioms Rotating.rate_from_line
