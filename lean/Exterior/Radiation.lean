import Exterior.Source

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology
variable {n : ℕ} {μ : Measure (Point n)} {f : Wave n}
variable {G D : ℝ → ℂ} {A : ℂ} {B T M : ℝ} {e : Point n}

theorem integrate_error {g h : Wave n} {a : ℂ} {W C : ℝ} (hw : 0 < W)
    (hf : Integrable f μ) (hg : Integrable (fun y => f y * g y) μ)
    (hh : Integrable (fun y => f y * h y) μ)
    (bound : ∀ᵐ y ∂μ, W * ‖a * g y - h y‖ ≤ C) :
    W * ‖a * (∫ y, f y * g y ∂μ) - ∫ y, f y * h y ∂μ‖ ≤ (∫ y, ‖f y‖ ∂μ) * C := by
  rw [← integral_const_mul,← integral_sub (hg.const_mul a) hh]
  have hi : Integrable (fun y => ‖f y‖ * (C/W)) μ := hf.norm.mul_const _
  have hpt : ∀ᵐ y ∂μ, ‖a * (f y * g y) - f y * h y‖ ≤ ‖f y‖ * (C/W) := by
    filter_upwards [bound] with y hy
    rw [mul_left_comm,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hw).mpr hy) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi hpt) hw.le).trans
  rw [integral_mul_const]
  exact le_of_eq (by field_simp)

theorem ScalarTail.radiates (s : ScalarTail n G D A B T) (hn : 1 ≤ n)
    (hf : Integrable f μ) (hm : 0 ≤ M) (hy : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    outgoing 1 (convolutionField μ f G) ∧ far 1 (convolutionField μ f G) (sourceFar μ f A) := by
  let L := ∫ y, ‖f y‖ ∂μ
  have hl : 0 ≤ L := integral_nonneg fun y => norm_nonneg _
  have hb := s.const
  have ht := s.large
  obtain ⟨C,hC,hcontrol⟩ := weight_control n hm
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (hcontrol.and (eventually_gt_atTop (2*M+2*T+1)))
  have high (r : ℝ) (hr : R ≤ r) : 2*M+1 ≤ r := by linarith [(hR r hr).2]
  have large (r : ℝ) (hr : R ≤ r) (e : Point n) (he : ‖e‖ = 1) (y : Point n) (h : ‖y‖ ≤ M) :
      T ≤ rangeTo e y r := by
    linarith [(range_bounds he h (high r hr)).lower,(hR r hr).2]
  have hr0 : 0 < R := by linarith [high R le_rfl]
  constructor
  · intro ε hε
    let P := 2*(2*B+4*M*B)
    refine ⟨max R (L*P/ε+1),lt_max_of_lt_left hr0,?_⟩
    intro r hr e he
    obtain ⟨hr,hr'⟩ := max_le_iff.mp hr
    have h0 := hr0.trans_le hr
    have hw : 0 < weight n r := by unfold weight; positivity
    obtain ⟨hg,hd,hder⟩ := s.differentiate hn hf hm hy he (hR r hr).2
    have hi : Integrable (fun y => f y * (Complex.I * G (rangeTo e y r))) μ := by
      simpa only [mul_left_comm (f _) Complex.I] using hg.const_mul Complex.I
    have hpt : ∀ᵐ y ∂μ, weight n r *
        ‖(1:ℂ) * raySlope D e y r - Complex.I * G (rangeTo e y r)‖ ≤ P/r := by
      filter_upwards [hy] with y h
      rw [one_mul]
      have hq := range_bounds he h (high r hr)
      exact s.shift_slope hq (large r hr e he y h) h0 ((hR r hr).1 e y hq).2
    have hi' := integrate_error hw hf hd hi hpt
    have hi'' : (∫ y, f y * (Complex.I * G (rangeTo e y r)) ∂μ) =
        Complex.I * convolutionField μ f G (r • e) := by
      unfold convolutionField
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
    rw [one_mul,hi''] at hi'
    rw [hder.deriv,Complex.ofReal_one,mul_one]
    refine lt_of_le_of_lt hi' ?_
    change L * (P/r) < ε
    rw [← mul_div_assoc,div_lt_iff₀ h0,mul_comm ε r]
    exact (div_lt_iff₀ hε).mp ((lt_add_one _).trans_le hr')
  · let P := C*B+2*B+2*M^2*‖A‖
    have hp : 0 ≤ P := by unfold P; positivity
    refine ⟨L*P+1,R,by positivity,hr0,?_⟩
    intro r hr e he
    have h0 := hr0.trans_le hr
    have hg := (s.differentiate hn hf hm hy he (hR r hr).2).1
    have hi : Integrable (fun y => f y * planeAmp A e y) μ := by
      refine hf.mul_bdd (c := ‖A‖) ?_ (Eventually.of_forall fun y => ?_)
      · exact (show Continuous (fun y => planeAmp A e y) by unfold planeAmp cisR; fun_prop).aestronglyMeasurable
      · simp [planeAmp]
    have hpt : ∀ᵐ y ∂μ, (1:ℝ) *
        ‖(weight n r:ℂ) * cisR (-r) * G (rangeTo e y r) - planeAmp A e y‖ ≤ P/r := by
      filter_upwards [hy] with y h
      rw [one_mul]
      have hq := range_bounds he h (high r hr)
      exact s.shift_field hq (large r hr e he y h) h0 ((hR r hr).1 e y hq).1
    have hi' := integrate_error zero_lt_one hf hg hi hpt
    rw [one_mul] at hi'
    rw [Complex.ofReal_one,mul_one,neg_mul,← mul_neg,← Complex.ofReal_neg]
    apply hi'.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h0.le

/-- Radiation is insensitive to a compactly supported splice. -/
theorem same_tail {v u F : Wave n} {k R : ℝ}
    (he : ∀ x : Point n, R < ‖x‖ → u x = v x)
    (hv : outgoing k v ∧ far k v F) : outgoing k u ∧ far k u F := by
  have heq (r : ℝ) (hr : R < r) (e : Point n) (h : ‖e‖ = 1) :
      u (r • e) = v (r • e) := by
    apply he
    rw [norm_smul,h,mul_one,Real.norm_eq_abs]
    exact hr.trans_le (le_abs_self _)
  constructor
  · intro ε hε
    obtain ⟨S,hs,hit⟩ := hv.1 ε hε
    refine ⟨max S (R+1),lt_max_of_lt_left hs,?_⟩
    intro r hr e h
    obtain ⟨h1,h2⟩ := max_le_iff.mp hr
    have h3 := (lt_add_one R).trans_le h2
    have hq : (fun t : ℝ => u (t • e)) =ᶠ[𝓝 r] (fun t => v (t • e)) := by
      filter_upwards [lt_mem_nhds h3] with t ht
      exact heq t ht e h
    rw [hq.deriv_eq,heq r h3 e h]
    exact hit r h1 e h
  · obtain ⟨C,S,hc,hs,hit⟩ := hv.2
    refine ⟨C,max S (R+1),hc,lt_max_of_lt_left hs,?_⟩
    intro r hr e h
    obtain ⟨h1,h2⟩ := max_le_iff.mp hr
    rw [heq r ((lt_add_one R).trans_le h2) e h]
    exact hit r h1 e h

theorem outgoing_three {μ : Measure (Point 3)} {f u : Wave 3}
    (hf : Integrable f μ) (hm : 0 ≤ M) (hy : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    (A : ℂ) {R : ℝ}
    (he : ∀ x : Point 3, R < ‖x‖ → u x = ∫ y, f y * spherical A ‖x-y‖ ∂μ) :
    outgoing 1 u ∧ far 1 u (sourceFar μ f A) :=
  same_tail he ((sphere_tail A).radiates (by decide) hf hm hy)

end Rotating
