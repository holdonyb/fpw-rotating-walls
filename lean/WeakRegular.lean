import EnergyCurrent
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
noncomputable section
namespace Rotating.Energy.Regular
open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane} {f : Wave 2}

def density (u : H Ω) : Wave 2 := fun x => conj (restrictValue Ω u x)

theorem local_int (u : H Ω) : LocallyIntegrable (density u) :=
  (Complex.conjCLE.toContinuousLinearMap.comp_memLp (restrictValue Ω u)).locallyIntegrable
    (by norm_num)

theorem complex_test (u : H Ω) (hu : helm Ω u = 0) (v : Smooth) (hv : tsupport v ⊆ Ω) :
    (∫ y, density u y * Ptest v y) = 0 := by
  have hs (a b : H Ω) : helm Ω a b = helm Ω b a := by
    rw [helm_apply,helm_apply]
    simp_rw [real_inner_comm (restrictValue Ω b)]
    exact congrArg (· - _) (Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _))
  have h1 := smooth_weak v hv u
  have h2 := smooth_weak v hv (im u)
  rw [hs,hu,zero_apply,real_inner_comm] at h1
  have hreal (x y : Square) : ⟪x,y⟫ = (inner ℂ x y).re := by
    rw [L2.inner_def,L2.inner_def]
    simp_rw [real_inner_eq_re_inner ℂ]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) x y)
  rw [hreal] at h1
  rw [hs,helm_I,hu,zero_apply,neg_zero,real_inner_comm] at h2
  change 0 = ⟪Complex.I • restrictValue Ω u,value (Ptest v)⟫ at h2
  rw [hreal,inner_smul_left,Complex.conj_I] at h2
  have h : inner ℂ (restrictValue Ω u) (value (Ptest v)) = 0 := by
    apply Complex.ext
    · exact h1.symm
    · simpa using h2.symm
  rw [L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [Mask.value_ae (Ptest v)] with x hx
  rw [hx,mul_comm]
  rfl

def conv (g f : Wave 2) : Wave 2 := convolution g f (ContinuousLinearMap.mul ℝ ℂ) volume

theorem partial_free {g : Wave 2} (hg : LocallyIntegrable g) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (i : Fin 2) : partialD i (conv g f) = conv g (partialD i f) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  funext x
  have hi := (hs.fderiv ℝ).convolutionExists_right (L.precompR (Plane)) hg
    (hc.continuous_fderiv (by simp)) x
  rw [partialD,conv, (hs.hasFDerivAt_convolution_right L hg hc x).fderiv,
    convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

theorem lap_free {g : Wave 2} (hg : LocallyIntegrable g) (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (x : Plane) :
    lap (conv g f) x = conv g (lap f) x := by
  change ∑ i, partialD i (partialD i (conv g f)) x = _
  have he (i : Fin 2) : partialD i (partialD i (conv g f)) =
      conv g (partialD i (partialD i f)) := by
    rw [partial_free hg (hc.of_le (by norm_num)) hs i,partial_free hg
      (partial_one hc i) (hs.fderiv_apply ℝ _) i]
  simp_rw [he]
  let q := fun i => partialD i (partialD i f)
  have hi (i : Fin 2) (_ : i ∈ Finset.univ) :
      Integrable (fun y => g y * q i (x-y)) := by
    have h1 : Continuous (q i) := ((partial_one hc i).continuous_fderiv_apply
      (by simp)).comp (continuous_id.prodMk continuous_const)
    have h2 : HasCompactSupport (q i) := (hs.fderiv_apply ℝ _).fderiv_apply ℝ _
    exact h2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hg h1 x
  change (∑ i, ∫ y, g y * q i (x-y)) = ∫ y, g y * lap f (x-y)
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [lap,Finset.mul_sum]
  rfl


theorem regular_test (u : H Ω) (hu : helm Ω u = 0)
    (hc : ContDiff ℝ (↑(⊤:ℕ∞)) f) (hs : HasCompactSupport f) (x : Plane)
    (hx : tsupport (fun y => f (x-y)) ⊆ Ω) :
    lap (conv (density u) f) x + conv (density u) f x = 0 := by
  have hc2 : ContDiff ℝ 2 f := contDiff_infty.mp hc 2
  let v := (hs.comp_homeomorph (Homeomorph.subLeft x)).toSchwartzMap
    (hc.comp (contDiff_const.sub contDiff_id))
  have he := complex_test u hu v hx
  obtain ⟨h1,h2⟩ := lap_compact hc2 hs
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hi := h2.convolutionExists_right L (local_int u) h1 x
  have hj := hs.convolutionExists_right L (local_int u) hc2.continuous x
  rw [lap_free (local_int u) hc2 hs,conv,conv,convolution_def,convolution_def,
    ← integral_add hi hj,← neg_eq_zero,← integral_neg]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with y
  rw [Ptest_apply]
  change -(density u y * lap f (x-y) + density u y * f (x-y)) =
    density u y * (-lap (fun t => f (x-t)) y - f (x-y))
  rw [lap_reflect hc2]
  ring

end Rotating.Energy.Regular
#print axioms Rotating.Energy.Regular.regular_test
