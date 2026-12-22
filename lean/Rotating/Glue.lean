import Rotating.Block
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Two separated transitions. Only the defect identities on the
particular fields are used. No global boundedness of the PDE operator. -/
noncomputable section
namespace Rotating
open Filter Topology
variable {E : Type*} [AddCommGroup E]

def bracket (P φ : AddMonoid.End E) (w : E) := P (φ w) - φ (P w)

theorem splice_residual (P χ α : AddMonoid.End E) (w z f : E)
    (aux : P w = f) (free : P z = bracket P χ w)
    (first : χ f = 0) (second : α (bracket P χ w) = 0) :
    P ((w - χ w) + (z - α z)) = f + bracket P (1 - α) z := by
  have hB : P (χ w) = bracket P χ w := by simp [bracket,aux,first]
  have hC : bracket P (1 - α) z = -(P (α z)) := by
    change P (z - α z) - (P z - α (P z)) = _
    rw [map_sub, free, second]
    abel
  rw [map_add,map_sub,map_sub,aux,hB,free,hC]
  abel

theorem exact_splice (P χ α : AddMonoid.End E) (w z f : E)
    (aux : P w = f) (free : P z = bracket P χ w)
    (first : χ f = 0) (second : α (bracket P χ w) = 0)
    (source : f = -(bracket P (1 - α) z)) :
    P ((w - χ w) + (z - α z)) = 0 := by
  rw [splice_residual P χ α w z f aux free first second,source,neg_add_cancel]

section
variable {X Z V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Dependence of the preconditioned solution of the coupled system on
arbitrary Banach parameters, including shape and collar translations. -/
theorem analytic_solve (A : X ≃L[ℝ] Z) {B : V → X →L[ℝ] Z} {b : V → Z} {p : V}
    (hB : AnalyticAt ℝ B p) (hb : AnalyticAt ℝ b p) (h0 : B p = A.toContinuousLinearMap) :
    ∃ u : V → X, AnalyticAt ℝ u p ∧ ∀ᶠ v in 𝓝 p, B v (u v) = b v := by
  let C := ContinuousLinearMap.compL ℝ X Z X (A.symm : Z →L[ℝ] X)
  let M := fun v => C (B v)
  have hm : AnalyticAt ℝ M p := (C.analyticAt _).comp hB
  have h1 : M p = 1 := by ext x; simp [M,C,h0]
  have hi : AnalyticAt ℝ Ring.inverse (M p) := by
    rw [h1]
    exact analyticAt_inverse (𝕜 := ℝ) (1 : (X →L[ℝ] X)ˣ)
  have ha : AnalyticAt ℝ (fun v => Ring.inverse (M v)) p :=
    AnalyticAt.comp (g := Ring.inverse) (f := M) hi hm
  have hd : AnalyticAt ℝ (fun v => A.symm (b v)) p :=
    ((A.symm : Z →L[ℝ] X).analyticAt _).comp hb
  refine ⟨fun v => Ring.inverse (M v) (A.symm (b v)), ((ContinuousLinearMap.apply ℝ X).analyticAt_bilinear _).comp₂ hd ha, ?_⟩
  have hunit : IsUnit (M p) := h1.symm ▸ isUnit_one
  filter_upwards [hm.continuousAt (Units.isOpen.mem_nhds hunit)] with v hv
  have he : M v * Ring.inverse (M v) = 1 := Ring.mul_inverse_cancel _ hv
  apply A.symm.injective
  exact DFunLike.congr_fun he (A.symm (b v))
end
end Rotating

