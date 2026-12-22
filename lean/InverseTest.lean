import WeakGreen
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ} {f : Wave n}

def freeField (f : Wave n) : Wave n :=
  convolution (fundamental n) f (ContinuousLinearMap.mul ℝ ℂ) volume

theorem field_eq (f : Wave n) (x : Point n) :
    freeField f x = ∫ y, f y * green n ‖x-y‖ := by
  rw [freeField, convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with y
  simp [fundamental,onRadius,mul_comm]

theorem partial_free (hn : 2 ≤ n) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (i : Fin n) : partialD i (freeField f) = freeField (partialD i f) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  funext x
  have hi := (hs.fderiv ℝ).convolutionExists_right (L.precompR (Point n)) (green_local hn)
    (hc.continuous_fderiv (by simp)) x
  rw [partialD,freeField, (hs.hasFDerivAt_convolution_right L (green_local hn) hc x).fderiv,
    convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

theorem lap_free (hn : 2 ≤ n) (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (x : Point n) :
    lap (freeField f) x = freeField (lap f) x := by
  change ∑ i, partialD i (partialD i (freeField f)) x = _
  have he (i : Fin n) : partialD i (partialD i (freeField f)) =
      freeField (partialD i (partialD i f)) := by
    rw [partial_free hn (hc.of_le (by norm_num)) hs i,partial_free hn
      (partial_one hc i) (hs.fderiv_apply ℝ _) i]
  simp_rw [he]
  let g := fun i => partialD i (partialD i f)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun y => fundamental n y * g i (x-y)) := by
    have h1 : Continuous (g i) := ((partial_one hc i).continuous_fderiv_apply
      (by simp)).comp (continuous_id.prodMk continuous_const)
    have h2 : HasCompactSupport (g i) := (hs.fderiv_apply ℝ _).fderiv_apply ℝ _
    exact h2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) (green_local hn) h1 x
  change (∑ i, ∫ y, fundamental n y * g i (x-y)) = ∫ y, fundamental n y * lap f (x-y)
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [lap,Finset.mul_sum]
  rfl

theorem partial_reflect (hc : ContDiff ℝ 1 f) (x : Point n) (i : Fin n) :
    partialD i (fun y => f (x-y)) = fun y => -partialD i f (x-y) := by
  funext y
  have hd := (hc.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y))
  change fderiv ℝ (f ∘ fun t => x-t) y _ = _
  rw [hd.fderiv]
  simp [partialD]

theorem lap_reflect (hc : ContDiff ℝ 2 f) (x y : Point n) :
    lap (fun t => f (x-t)) y = lap f (x-y) := by
  apply Finset.sum_congr rfl
  intro i _
  change partialD i (partialD i (fun t => f (x-t))) y = partialD i (partialD i f) (x-y)
  rw [partial_reflect (hc.of_le (by norm_num))]
  have he := congrFun (partial_reflect (partial_one hc i) x i) y
  unfold partialD at *
  rw [fderiv_fun_neg,neg_apply,he,neg_neg]


theorem free_equation (hn : 2 ≤ n) (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (x : Point n) : -lap (freeField f) x - freeField f x = f x := by
  have h0 : ContDiff ℝ 2 (fun y => f (x-y)) :=
    hc.comp (contDiff_const.sub contDiff_id)
  have he := weak_green hn h0 (hs.comp_homeomorph (Homeomorph.subLeft x))
  rw [sub_zero] at he
  obtain ⟨h1,h2⟩ := lap_compact hc hs
  have hi := h2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) (green_local hn) h1 x
  have hj := hs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) (green_local hn) hc.continuous x
  rw [lap_free hn hc hs,freeField,freeField,convolution_def,convolution_def,
    sub_eq_add_neg,← neg_add,← integral_add hi hj,← integral_neg,← he]
  apply integral_congr_ae
  filter_upwards with y
  rw [lap_reflect hc]
  simp [fundamental,onRadius]
  ring

theorem true_free_inverse (hn : 2 ≤ n) (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ContDiff ℝ 2 (freeField f) ∧
    (∀ x, -lap (freeField f) x - freeField f x = f x) ∧
    outgoing 1 (freeField f) ∧ far 1 (freeField f) (sourceFar volume f (greenAmp n)) := by
  have hcd := hs.contDiff_convolution_right (n := 2) (ContinuousLinearMap.mul ℝ ℂ)
    (green_local hn) (by simpa using hc)
  refine ⟨by simpa [freeField] using hcd,free_equation hn hc hs,?_⟩
  obtain ⟨M,hM⟩ := hs.isBounded.subset_closedBall (0 : Point n)
  let μ := (volume : Measure (Point n)).restrict (tsupport f)
  have hy : ∀ᵐ y ∂μ, ‖y‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem (isClosed_tsupport f).measurableSet] with y h
    have := hM h
    rw [mem_closedBall,dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hi : Integrable f μ := (hc.continuous.integrable_of_hasCompactSupport hs).restrict
  have eq (g : Wave n) : (∫ y, f y * g y ∂μ) = ∫ y, f y * g y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy'
    rw [image_eq_zero_of_notMem_tsupport hy',zero_mul]
  have hF : sourceFar volume f (greenAmp n) = sourceFar μ f (greenAmp n) :=
    funext fun e => (eq (fun y => planeAmp (greenAmp n) e y)).symm
  rw [hF]
  apply physical_tail hn hi (le_max_right M 0) hy (R := 0)
  intro x _
  rw [field_eq,eq (fun y => green n ‖x-y‖)]

end Rotating
#print axioms Rotating.true_free_inverse