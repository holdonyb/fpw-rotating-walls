import RingLimit
import PDETest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ} {ε : ℝ} {W : Fin n → Wave n} {x : Point n}

def divergence (W : Fin n → Wave n) (x : Point n) :=
  ∑ i, fderiv ℝ (W i) x (EuclideanSpace.single i 1)

def normalFlux (W : Fin n → Wave n) (x : Point n) :=
  (angularArea (n+2) : ℂ) * (‖x‖ : ℂ)^(n-1) *
    ∑ i, ((x i : ℂ) / ‖x‖) * W i x

theorem compact_div (hc : ∀ i, ContDiff ℝ 1 (W i)) (hs : ∀ i, HasCompactSupport (W i)) :
    Integrable (divergence W) ∧ (∫ x, divergence W x) = 0 := by
  let d := fun i x => fderiv ℝ (W i) x (EuclideanSpace.single i 1)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (d i) :=
    (((hc i).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      ((hs i).fderiv_apply ℝ _)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold divergence
  rw [integral_finsetSum _ hi]
  apply Finset.sum_eq_zero
  intro i h
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := W i) (v := EuclideanSpace.single i 1)
    (by simp) (by simpa [d] using hi i h)
    (by simpa using (hc i).continuous.integrable_of_hasCompactSupport (μ := volume) (hs i))
    (fun _ _ => differentiableAt_const _) (fun a _ => (hc i).differentiable (by simp) a)
  simpa [d] using hh

theorem mask_smooth (he : 0 < ε) {f : Wave n}
    (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 f x) : ContDiff ℝ 1 (mask ε * f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Point n) he] with y hy
    rw [mem_ball,dist_zero_right] at hy
    simp [mask,transition_small he hy.le]
  · have hm : ContDiffAt ℝ 1 (mask ε) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((transition_smooth ε).contDiffAt.comp x (contDiffAt_id.norm ℝ hx))
    exact hm.mul (hf x hx)

theorem mask_deriv (hx : x ≠ 0) (i : Fin n) :
    fderiv ℝ (mask ε) x (EuclideanSpace.single i 1) =
      ((deriv (transition ε) ‖x‖ : ℝ) : ℂ) * ((x i : ℂ) / ‖x‖) := by
  have hd := ((transition_smooth ε).differentiable (by simp) ‖x‖).hasDerivAt.ofReal_comp
  have h := radial_gradient (y := 0) hx (by simpa using hd :
    HasDerivAt (fun r => (transition ε r : ℂ)) ((deriv (transition ε) ‖x‖ : ℝ) : ℂ) ‖x-0‖) i
  have h0 : (onRadius (fun r => (transition ε r : ℂ)) (0:Point n)) = mask ε := by
    funext z; simp [onRadius,mask]
  rw [h0,sub_zero] at h
  rw [h]
  ring

theorem flux_cut (hn : 1 ≤ n) (hx : x ≠ 0)
    (hc : ∀ i, ContDiffAt ℝ 1 (W i) x) :
    divergence (fun i => mask ε * W i) x =
      mask ε x * divergence W x + ringWeight ε x • normalFlux W x := by
  have hm : ContDiffAt ℝ 1 (mask ε) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((transition_smooth ε).contDiffAt.comp x (contDiffAt_id.norm ℝ hx))
  have hd (i : Fin n) := (hm.differentiableAt (by simp)).hasFDerivAt.mul
    ((hc i).differentiableAt (by simp)).hasFDerivAt
  have hA := Complex.ofReal_ne_zero.mpr (area_pos hn).ne'
  have hr := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx).ne'
  unfold divergence normalFlux ringWeight density
  rw [Complex.real_smul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hd i).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,mask_deriv hx,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp

theorem punctured_div (hn : 1 ≤ n)
    (hc : ∀ i x, x ≠ 0 → ContDiffAt ℝ 1 (W i) x) (hs : ∀ i, HasCompactSupport (W i))
    (hi : Integrable (divergence W)) {L : ℂ}
    (hl : Tendsto (normalFlux W) (𝓝[≠] 0) (𝓝 L)) :
    (∫ x, divergence W x) + L = 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have hc' (e : ℝ) (he : 0 < e) := compact_div
    (fun i => mask_smooth he (hc i)) (fun i => (hs i).mul_left)
  have hi' (e : ℝ) : Integrable (fun x => mask e x * divergence W x) :=
    hi.bdd_mul (mask_cont n e).aestronglyMeasurable (Eventually.of_forall mask_le)
  have heq (e : ℝ) :
      (fun x => ringWeight e x • normalFlux W x) =ᵐ[volume]
      fun x => divergence (fun i => mask e * W i) x - mask e x * divergence W x := by
    filter_upwards [show ∀ᵐ x : Point n, x ≠ 0 from by simp [ae_iff]] with x hx
    rw [flux_cut hn hx (fun i => hc i x hx),add_sub_cancel_left]
  have ht := ring_test hn hl (fun e he => ((hc' e he).1.sub (hi' e)).congr (heq e).symm)
  apply tendsto_nhds_unique ((mask_integral hi).add ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [integral_congr_ae (heq e),integral_sub (hc' e he).1 (hi' e),(hc' e he).2]
  abel

end Rotating
#print axioms Rotating.punctured_div