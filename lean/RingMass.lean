import AreaTest
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Real Set Metric Function
variable {n : ℕ} {ε : ℝ}

def transition (ε r : ℝ) := smoothTransition (r/ε - 1)

theorem transition_smooth (ε : ℝ) : ContDiff ℝ 1 (transition ε) := by
  exact (smoothTransition.contDiff (n := 1)).comp ((contDiff_id.div_const ε).sub contDiff_const)

theorem transition_small (he : 0 < ε) {r : ℝ} (hr : r ≤ ε) : transition ε r = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one he).mpr hr))

theorem transition_big (he : 0 < ε) {r : ℝ} (hr : 2*ε ≤ r) : transition ε r = 1 :=
  smoothTransition.one_of_one_le (by have := (le_div_iff₀ he).mpr hr; linarith)

theorem transition_support (he : 0 < ε) :
    support (deriv (transition ε)) ⊆ Icc ε (2*ε) := by
  intro r hr
  constructor
  · by_contra! h
    have h0 : transition ε =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy using transition_small he (le_of_lt hy)
    exact hr (by rw [h0.deriv_eq,deriv_const])
  · by_contra! h
    have h1 : transition ε =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with y hy using transition_big he (le_of_lt hy)
    exact hr (by rw [h1.deriv_eq,deriv_const])

theorem transition_int (he : 0 < ε) :
    Integrable (deriv (transition ε)) ∧ (∫ r in Ioi 0, deriv (transition ε) r) = 1 := by
  have h := transition_smooth ε
  have hi : Integrable (deriv (transition ε)) :=
    (h.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (transition_support he))
  have ht : Tendsto (transition ε) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2*ε)] with r hr using (transition_big he hr).symm
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h.continuous.continuousWithinAt
    (fun r _ => (h.differentiable (by simp) r).hasDerivAt) hi.integrableOn ht,
    transition_small he he.le, sub_zero]

theorem area_pos (hn : 1 ≤ n) : 0 < angularArea (n+2) := by
  rw [area_gamma n hn]
  exact div_pos (by positivity) (Gamma_pos_of_pos (by positivity))

def density (n : ℕ) (ε r : ℝ) := deriv (transition ε) r / (angularArea (n+2) * r^(n-1))
def ringWeight (ε : ℝ) (x : Point n) := density n ε ‖x‖

theorem ring_pos (hn : 1 ≤ n) (he : 0 < ε) (x : Point n) : 0 ≤ ringWeight ε x := by
  have hm : Monotone (transition ε) :=
    fun _ _ h => smoothTransition.monotone (sub_le_sub (div_le_div_of_nonneg_right h he.le) le_rfl)
  exact div_nonneg hm.deriv_nonneg (mul_nonneg (area_pos hn).le (by positivity))

theorem ring_mass (hn : 1 ≤ n) (he : 0 < ε) :
    Integrable (ringWeight (n := n) ε) ∧ (∫ x : Point n, ringWeight ε x) = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hp := area_pos hn
  have eq : (fun r : ℝ => r^(n-1) • density n ε r) =ᵐ[volume.restrict (Ioi 0)]
      fun r => deriv (transition ε) r / angularArea (n+2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h : 0 < r := hr
    simp only [density,smul_eq_mul]
    field_simp
  obtain ⟨hi,ht⟩ := transition_int he
  unfold ringWeight
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := density n ε),finrank_euclideanSpace,
      Fintype.card_fin]
    exact (hi.integrableOn.div_const _).congr eq.symm
  · rw [integral_fun_norm_addHaar volume (density n ε),finrank_euclideanSpace,
      Fintype.card_fin,integral_congr_ae eq,integral_div,ht,nsmul_eq_mul,smul_eq_mul,← mul_assoc]
    have ha := real_area n hn
    rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace,Fintype.card_fin] at ha
    rw [ha]
    field_simp
end Rotating
#print axioms Rotating.ring_mass