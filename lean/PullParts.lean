import PullAxes
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask
open scoped RealInnerProductSpace
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane} {F : Plane ≃ₜ Plane}

theorem integrable_pair {f g : Wave 2} (hf : Continuous f) (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable (fun x => ⟪f x,g x⟫) := by
  apply (hf.inner hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport g) hs
  intro x hx
  by_contra h
  exact hx (by change ⟪f x,g x⟫ = 0; rw [image_eq_zero_of_notMem_tsupport h,inner_zero_right])

theorem dcont {f : Wave 2} (hf : ContDiff ℝ 1 f) (j : Fin 2) :
    Continuous (partialD j f) :=
  (hf.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

def flux (g f : Wave 2) (x : Plane) : ℝ :=
  ∑ j, ⟪partialD j g x,partialD j f x⟫

theorem parts {g : Wave 2} (hg : ContDiff ℝ 1 g) (φ : Smooth) (hs : HasCompactSupport ⇑φ) :
    (∫ x, flux g φ x) = ∫ x, ⟪g x,(Ptest φ + φ : Smooth) x⟫ := by
  let h := fun i => partialD i φ
  have hi (j : Fin 2) : ContDiff ℝ 1 (h j) := partial_one (φ.smooth 2) _
  have hc (j : Fin 2) : HasCompactSupport (h j) := hs.fderiv_apply ℝ _
  have h1 (j : Fin 2) := integrable_pair (dcont hg j) (hi j).continuous (hc j)
  have h2 (j : Fin 2) := integrable_pair hg.continuous (dcont (hi j) j)
    ((hc j).fderiv_apply ℝ (axis j))
  have he (j : Fin 2) : (∫ x, ⟪partialD j g x,h j x⟫) =
      -(∫ x, ⟪g x,partialD j (h j) x⟫) := by
    have ht := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := volume) (B := innerSL ℝ) (v := axis j) (f := g) (g := h j)
      (h1 j) (h2 j) (integrable_pair hg.continuous (hi j).continuous (hc j))
      (fun x _ => hg.differentiable (by simp) x)
      (fun x _ => (hi j).differentiable (by simp) x)
    exact (neg_eq_iff_eq_neg.mp ht.symm)
  change (∫ x, ∑ j, ⟪partialD j g x,h j x⟫) = _
  rw [integral_finsetSum _ (fun j _ => h1 j)]
  simp_rw [he]
  rw [Finset.sum_neg_distrib,← integral_finsetSum _ (fun j _ => h2 j),← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_apply,Ptest_apply,sub_add_cancel,inner_neg_right]
  change _ = -⟪g x,∑ j, partialD j (h j) x⟫
  rw [inner_sum]

def J (F : Plane ≃ₜ Plane) (x : Plane) := |(fderiv ℝ F x).det|

theorem change (hF : ContDiff ℝ 1 F) (g : Plane → ℝ) :
    (∫ y, g y) = ∫ x, J F x * g (F x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f := F) (f' := fderiv ℝ F)
    volume MeasurableSet.univ (fun x _ => (hF.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    F.injective.injOn g
  simpa [J,smul_eq_mul,F.surjective.range_eq] using h

theorem linear_flux (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (f φ : Smooth) (hs : HasCompactSupport ⇑φ) :
    (∫ x, J F x * flux (⇑f ∘ F.symm) φ (F x)) =
    ∫ x, ⟪f x,J F x • (Ptest φ + φ : Smooth) (F x)⟫ := by
  rw [← change hF,parts ((f.smooth 1).comp hi) φ hs,change hF]
  simp only [Function.comp_apply,F.symm_apply_apply,real_inner_smul_right]

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.linear_flux
