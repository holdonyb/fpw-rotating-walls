import Rotating.Contract
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Rotating
open Real Filter Topology
variable {n : ℕ} {e y : Point n} {M r : ℝ}

def rangeTo (e y : Point n) (r : ℝ) := ‖r • e - y‖
def speed (e y : Point n) (r : ℝ) := (r - inner ℝ e y) / rangeTo e y r

theorem range_sq (he : ‖e‖ = 1) (y : Point n) (r : ℝ) :
    rangeTo e y r ^ 2 = r^2 - 2*r*inner ℝ e y + ‖y‖^2 := by
  rw [rangeTo,norm_sub_sq_real,real_inner_smul_left,norm_smul,he,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring

theorem range_deriv (he : ‖e‖ = 1) (hp : 0 < rangeTo e y r) :
    HasDerivAt (rangeTo e y) (speed e y r) r := by
  have h : HasDerivAt (fun t => rangeTo e y t ^ 2) (2*r-2*inner ℝ e y) r := by
    simp_rw [range_sq he y]
    have h1 := (hasDerivAt_id' r).pow 2
    have h2 := ((hasDerivAt_id' r).const_mul 2).mul_const (inner ℝ e y)
    simpa using! (h1.sub h2).add_const (‖y‖^2)
  have ht := h.sqrt (pow_ne_zero _ hp.ne')
  have hr (t : ℝ) : √(rangeTo e y t ^ 2) = rangeTo e y t := sqrt_sq (norm_nonneg _)
  simp only [hr] at ht
  convert! ht using 1
  unfold speed
  field_simp

structure RangeBounds (e y : Point n) (M r : ℝ) : Prop where
  lower : r/2 ≤ rangeTo e y r
  pos : 0 < rangeTo e y r
  shift : |rangeTo e y r - r| ≤ M
  phase : |rangeTo e y r - (r - inner ℝ e y)| ≤ 2*M^2 / r
  speed_unit : |speed e y r| ≤ 1
  speed_error : |speed e y r - 1| ≤ 4*M / r

theorem range_bounds (he : ‖e‖ = 1) (hy : ‖y‖ ≤ M) (hr : 2*M+1 ≤ r) :
    RangeBounds e y M r := by
  let d := rangeTo e y r
  let u := inner ℝ e y
  have hm := (norm_nonneg _).trans hy
  have h0 : 0 < r := by linarith
  have hs : |d-r| ≤ M := by
    have h := abs_norm_sub_norm_le (r • e - y) (r • e)
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,he,mul_one,
      Real.norm_eq_abs,abs_of_pos h0] at h
    exact h.trans hy
  have hu : |u| ≤ ‖y‖ := by simpa [he,u] using abs_real_inner_le_norm e y
  have hu1 := (abs_le.mp (hu.trans hy)).1
  have hu2 := (abs_le.mp (hu.trans hy)).2
  have ha := abs_le.mp hs
  have hl : r/2 ≤ d := by linarith
  have hp : 0 < d := by linarith
  have hu' : 0 < r-u := by linarith
  have heq : d^2 = r^2-2*r*u+‖y‖^2 := range_sq he y r
  have hle : r-u ≤ d := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hsq
    nlinarith
  refine ⟨hl,hp,hs,?_,?_,?_⟩
  · change |d-(r-u)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hle),le_div_iff₀ h0]
    have hmul := mul_le_mul_of_nonneg_left
      (show r ≤ 2*(d+(r-u)) by linarith) (sub_nonneg.mpr hle)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hy 2]
  · change |(r-u)/d| ≤ _
    rw [abs_of_pos (div_pos hu' hp),div_le_iff₀ hp,one_mul]
    exact hle
  · change |(r-u)/d-1| ≤ _
    rw [div_sub_one hp.ne',abs_div,abs_of_nonpos (sub_nonpos.mpr hle),abs_of_pos hp,
      div_le_div_iff₀ hp h0]
    nlinarith


theorem RangeBounds.weight_ratio {n : ℕ} {e y : Point n}
    (h : RangeBounds e y M r) (hr : 0 < r) :
    |r / rangeTo e y r - 1| ≤ 2*M/r := by
  rw [div_sub_one h.pos.ne',abs_div,abs_of_pos h.pos,abs_sub_comm,
    div_le_div_iff₀ h.pos hr]
  have := h.shift
  have hm := (abs_nonneg _).trans this
  nlinarith [h.lower]

theorem weight_control (n : ℕ) {M : ℝ} (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ e y : Point n,
    RangeBounds e y M r → |weight n r / weight n (rangeTo e y r) - 1| ≤ C / r ∧
    weight n r / weight n (rangeTo e y r) ≤ 2 := by
  have hdiff : ContDiffAt ℝ 1 (weight n) 1 := by
    unfold weight
    fun_prop (disch := norm_num)
  obtain ⟨K,S,hS,hLip⟩ := hdiff.hasStrictFDerivAt one_ne_zero |>.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hS
  let C := (K:ℝ)*(2*M)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop C,
    (tendsto_const_nhds (x := 2*M) |>.div_atTop tendsto_id).eventually
      (gt_mem_nhds hδ)] with r hr hc hδ'
  intro e y h
  have h1 : weight n 1 = 1 := by simp [weight]
  have h2 := h.weight_ratio hr
  have h3 : r / rangeTo e y r ∈ S := by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq]
    exact h2.trans_lt hδ'
  have h4 := hLip.dist_le_mul _ h3 _ (mem_of_mem_nhds hS)
  rw [h1,Real.dist_eq,Real.dist_eq] at h4
  have hw : weight n (r / rangeTo e y r) = weight n r / weight n (rangeTo e y r) :=
    Real.div_rpow hr.le h.pos.le _
  rw [hw] at h4
  have hx := h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [← mul_div_assoc] at hx
  refine ⟨hx,?_⟩
  have hh := (abs_le.mp (hx.trans (div_le_one_of_le₀ hc hr.le))).2
  linarith

end Rotating
