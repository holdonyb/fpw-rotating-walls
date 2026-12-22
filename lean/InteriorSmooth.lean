import InteriorMoments
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Real Laplacian LineDeriv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

theorem inverse_pair (a : Smooth) (v : One) :
    (∫ x, 𝓕⁻ a x * v x) = ∫ x, a x * 𝓕⁻ (⇑v) x := by
  rw [SchwartzMap.fourierInv_coe]
  have he : (-innerₗ Plane).flip = -innerₗ Plane := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  simpa [he] using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := -innerₗ Plane)
    Real.continuous_fourierChar continuous_inner.neg (a.integrable (μ := volume)) (L1.integrable_coeFn v)

theorem smooth_rep (u : Square) (hu : ∀ s, MemSobolev s 2 (u : DistField)) :
    ∃ f : Wave 2, ContDiff ℝ (↑(⊤:ℕ∞)) f ∧ ⇑u =ᵐ[volume] f := by
  obtain ⟨v,hv⟩ := (hu 2).fourier_memL1 (by norm_num [Plane,Point])
  have hf : ContDiff ℝ (↑(⊤:ℕ∞)) (𝓕⁻ (⇑v)) := by
    have h : ContDiff ℝ (↑(⊤:ℕ∞)) (𝓕 (⇑v)) :=
      Real.contDiff_fourier (fun n _ => moments _ hu v hv n)
    rw [show 𝓕⁻ (⇑v) = (𝓕 (⇑v)) ∘ (fun x => -x) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact h.comp contDiff_neg
  refine ⟨_,hf,identify ((Lp.memLp u).locallyIntegrable (by norm_num))
    hf.continuous.locallyIntegrable ?_⟩
  intro a
  have he : (u : DistField) = 𝓕⁻ (v : DistField) := by
    rw [← hv,FourierTransform.fourierInv_fourier_eq]
  have hh := congrArg (fun t : DistField => t a) he
  rw [← inverse_pair]
  simpa only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply,
    smul_eq_mul] using hh

theorem local_smooth {V : Set Plane} {u : Square} (h : LocalEquation V u)
    {a : Smooth} (ha : Inside V a) :
    ∃ f : Wave 2, ContDiff ℝ (↑(⊤:ℕ∞)) f ∧ (fun x => a x * u x) =ᵐ[volume] f := by
  obtain ⟨w,hw⟩ := memSobolev_zero_iff.mp (base a u)
  obtain ⟨f,hf,he⟩ := smooth_rep w (by rw [← hw]; exact all_orders h ha)
  refine ⟨f,hf,EventuallyEq.trans ?_ he⟩
  apply identify (product_local a.continuous ((Lp.memLp u).locallyIntegrable (by norm_num)))
    ((Lp.memLp w).locallyIntegrable (by norm_num))
  intro b
  have hh := congrArg (fun t : DistField => t b) hw
  simpa only [localize,Lp.toTemperedDistribution_apply,smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth,smul_eq_mul,mul_assoc,mul_left_comm] using hh

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.local_smooth
