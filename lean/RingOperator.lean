import LineProof

noncomputable section
namespace Rotating
open Filter Topology Set Real MeasureTheory

def propagation (n : ℕ) (R D y z : ℝ) : ℂ :=
  meridianIntegral angularArea (sampled green) n (fun _ => 1) D (2 * √((R+y)*(R+z)))

theorem ring_estimate {n : ℕ} (hn : 3 ≤ n) {lo hi : ℝ} (hl : 0 < lo) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ D ∈ Icc lo hi, ∀ y z : ℝ, -M ≤ y → -M ≤ z →
      ‖propagation n R D y z - green 2 D‖ ≤ C / √R := by
  obtain ⟨C,hC,h⟩ := Line.green_rate (hi := hi) hl n hn
  obtain ⟨H,hH⟩ := eventually_atTop.1 h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (2*M),eventually_gt_atTop (0:ℝ)]
    with R h1 h2 h3
  intro D hD y z hy hz
  have hL : R ≤ 2 * √((R+y)*(R+z)) := by
    have h4 : (R/2)^2 ≤ (R+y)*(R+z) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    linarith [Real.le_sqrt_of_sq_le h4]
  exact (hH _ (h1.trans hL) D hD).trans
    (div_le_div_of_nonneg_left hC.le (sqrt_pos_of_pos h3) (sqrt_le_sqrt hL))

variable {X Y E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The feedback variable is the field restricted to the first annulus.
The first commutator acts in the weak equation, after this transfer. -/
theorem operator_rate {n : ℕ} (hn : 3 ≤ n)
    {lo hi : ℝ} (hl : 0 < lo) (M : ℝ)
    (D : X → Y → ℝ) (y : X → ℝ) (z : Y → ℝ)
    (hD : ∀ x t, D x t ∈ Icc lo hi) (hy : ∀ x, -M ≤ y x) (hz : ∀ t, -M ≤ z t)
    (μ : Measure Y) (B : E → Y → ℂ) (b : ℝ) (hb : 0 < b)
    (hB : ∀ w, Integrable (B w) μ ∧ (∫ t, ‖B w t‖ ∂μ) ≤ b * ‖w‖)
    (K : ℝ → E →L[ℝ] C(X,ℂ)) (L : E →L[ℝ] C(X,ℂ))
    (hK : ∀ᶠ R in atTop, ∀ w x, K R w x - L w x =
      ∫ t, (propagation n R (D x t) (y x) (z t) - green 2 (D x t)) * B w t ∂μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ‖K R - L‖ ≤ C / √R := by
  obtain ⟨C,hC,h⟩ := ring_estimate (hi := hi) hn hl M
  refine ⟨C*b,mul_pos hC hb,?_⟩
  filter_upwards [h,hK,eventually_gt_atTop (0:ℝ)] with R he heq hr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖K R w x - L w x‖ ≤ _
  rw [heq]
  apply le_trans (norm_integral_le_of_norm_le ((hB w).1.norm.const_mul (C/√R)) _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hB w).2 (by positivity : 0 ≤ C/√R)).trans_eq (by ring)
  · filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (he _ (hD x t) _ _ (hy x) (hz t)) (norm_nonneg _)

end Rotating
#print axioms Rotating.operator_rate