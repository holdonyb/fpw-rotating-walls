import InteriorPatch
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform Mask LineDeriv
open scoped SchwartzMap Real Laplacian LineDeriv ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def bar (u : Square) : Square := (Complex.conjCLE.toContinuousLinearMap.comp_memLp u).toLp _

theorem bar_ae (u : Square) : ⇑(bar u) =ᵐ[volume] fun x => conj (u x) :=
  (Complex.conjCLE.toContinuousLinearMap.comp_memLp u).coeFn_toLp

theorem real_test (u : Square) (φ : Smooth) :
    ⟪u,value φ⟫ = ((bar u : DistField) φ).re := by
  have h : ⟪u,value φ⟫ = (inner ℂ u (value φ)).re := by
    rw [L2.inner_def,L2.inner_def]
    simp_rw [real_inner_eq_re_inner ℂ]
    exact integral_re (L2.integrable_inner (𝕜 := ℂ) u (value φ))
  rw [h,L2.inner_def,Lp.toTemperedDistribution_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [value_ae φ,bar_ae u] with x hx hx'
  rw [hx,hx']
  rfl

theorem Ptest_delta (φ : Smooth) : Ptest φ = -(Δ φ) - φ := by
  ext x
  rw [Ptest_apply,sub_apply,neg_apply,lap_apply]

theorem Ptest_I (φ : Smooth) : Ptest (Complex.I • φ) = Complex.I • Ptest φ := by
  rw [Ptest_delta,Ptest_delta,smul_sub,smul_neg]
  simp only [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ),
    lineDerivOp_smul,Finset.smul_sum]

theorem weak_complex {V : Set Plane} {u q : Square} {g : Smooth}
    (h : ∀ φ : Smooth, tsupport ⇑φ ⊆ V →
      ⟪value (Ptest φ),u⟫ + ⟪q,value φ⟫ = ⟪value g,value φ⟫)
    (φ : Smooth) (hs : tsupport ⇑φ ⊆ V) :
    (Δ (bar u : DistField)) φ =
      (bar q : DistField) φ - (bar u : DistField) φ - (bar (value g) : DistField) φ := by
  have hh (ψ : Smooth) (hψ : tsupport ⇑ψ ⊆ V) := h ψ hψ
  simp_rw [real_inner_comm u (value (Ptest _)),real_test] at hh
  have h1 := hh φ hs
  have h2 := hh (Complex.I • φ) ((tsupport_smul_subset_right (fun _ => Complex.I) ⇑φ).trans hs)
  rw [Ptest_I] at h2
  rw [laplacian_apply_apply]
  simp only [Ptest_delta,map_smul,map_sub,map_neg,smul_eq_mul,Complex.I_mul_re,
    Complex.sub_re,Complex.neg_re,Complex.sub_im,Complex.neg_im] at h1 h2 ⊢
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im] <;> linarith

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.weak_complex
