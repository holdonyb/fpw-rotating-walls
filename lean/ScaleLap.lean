import AxisSymmetry
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.CompMul

noncomputable section
namespace Rotating
open Filter Topology MeasureTheory
variable {n : ℕ} {x : Point n} {u : Wave n}

theorem lap_frame (hu : ContDiffAt ℝ 2 u x) (b : OrthonormalBasis (Fin n) ℝ (Point n)) :
    lap u x = ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
  have hd := (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)
  have h := congrFun ((InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    u (EuclideanSpace.basisFun (Fin n) ℝ)).symm.trans
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b)) x
  rw [lap_formula hd,diagonal_apply]
  simpa [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply] using h

theorem second_linear (L : Point n →L[ℝ] Point n) (hu : ContDiffAt ℝ 2 u (L x)) (v : Point n) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v v =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L v) := by
  let C := (ContinuousLinearMap.compL ℝ (Point n) (Point n) ℂ).flip L
  have h1 : fderiv ℝ (u ∘ L) =ᶠ[𝓝 x] C ∘ (fderiv ℝ u ∘ L) := by
    filter_upwards [(L.continuous.tendsto x).eventually (hu.eventually (by simp))] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hd := (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)
  rw [h1.fderiv_eq,(C.hasFDerivAt.comp x (hd.hasFDerivAt.comp x L.hasFDerivAt)).fderiv]
  rfl

abbrev Ortho (n : ℕ) := Point n ≃ₗᵢ[ℝ] Point n

def dilation (k : ℝ) (O : Ortho n) : Point n →L[ℝ] Point n := k • O.toContinuousLinearEquiv.toContinuousLinearMap

theorem lap_dilate (k : ℝ) (O : Ortho n) (hu : ContDiffAt ℝ 2 u (dilation k O x)) :
    lap (u ∘ dilation k O) x = (k:ℂ)^2 * lap u (dilation k O x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [lap_frame (hu.comp x (dilation k O).contDiff.contDiffAt) b,
    lap_frame hu (b.map O),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [second_linear _ hu,OrthonormalBasis.map_apply]
  have h (y) : dilation k O y = k • O y := rfl
  rw [h (b i),map_smul,map_smul,smul_apply,Complex.real_smul,Complex.real_smul]
  ring

end Rotating
#print axioms Rotating.lap_dilate
