import RingMass

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ} {ε : ℝ}

theorem ring_test (hn : 1 ≤ n) {F : Wave n} {L : ℂ}
    (h : Tendsto F (𝓝[≠] 0) (𝓝 L))
    (hi : ∀ e : ℝ, 0 < e → Integrable (fun x => ringWeight e x • F x)) :
    Tendsto (fun e : ℝ => ∫ x, ringWeight e x • F x) (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  obtain ⟨r,hr,hs⟩ := Metric.tendsto_nhdsWithin_nhds.mp h (δ/2) (half_pos hd)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr))]
    with e he he'
  have he0 : 0 < e := he
  have he1 : e < r/2 := he'
  obtain ⟨hw,hm⟩ := ring_mass hn he0
  have hL : (∫ x : Point n, ringWeight e x • L) = L := by
    rw [integral_smul_const,hm,one_smul]
  rw [dist_eq_norm]
  conv_lhs => arg 1; rhs; rw [← hL]
  rw [← integral_sub (hi e he0) (hw.smul_const L)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (δ/2)) _) _
  rotate_left
  · rw [integral_mul_const,hm,one_mul]; exact half_lt_self hd
  · filter_upwards with x
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ring_pos hn he0 x)]
    by_cases hz : deriv (transition e) ‖x‖ = 0
    · simp [ringWeight,density,hz]
    have hx := transition_support he0 (show ‖x‖ ∈ Function.support (deriv (transition e)) from hz)
    have hne : x ≠ 0 := norm_pos_iff.mp (he0.trans_le hx.1)
    have hl := hs (show x ∈ ({0} : Set (Point n))ᶜ from hne)
      (by rw [dist_zero_right]; linarith [hx.2])
    rw [dist_eq_norm] at hl
    exact mul_le_mul_of_nonneg_left hl.le (ring_pos hn he0 x)

def mask (ε : ℝ) (x : Point n) : ℂ := transition ε ‖x‖

theorem mask_cont (n : ℕ) (ε : ℝ) : Continuous (mask (n := n) ε) :=
  Complex.continuous_ofReal.comp ((transition_smooth ε).continuous.comp continuous_norm)

theorem mask_le (x : Point n) : ‖mask ε x‖ ≤ 1 := by
  rw [mask,transition,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem mask_integral [NeZero n] {F : Wave n} (hi : Integrable F) :
    Tendsto (fun e : ℝ => ∫ x, mask e x * F x) (𝓝[>] 0) (𝓝 (∫ x, F x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖) _ _ hi.norm
  · filter_upwards [show ∀ᵐ x : Point n, x ≠ 0 from by simp [ae_iff]] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos (norm_pos_iff.mpr hx)))] with e he he'
    have h : e < ‖x‖/2 := he'
    rw [mask,transition_big (show 0 < e from he) (by linarith),Complex.ofReal_one,one_mul]
  · exact Eventually.of_forall fun e => (mask_cont n e).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (mask_le x)

end Rotating
#print axioms Rotating.ring_test