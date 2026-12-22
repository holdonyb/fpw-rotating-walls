import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Schur elimination on the two fixed annuli. -/
noncomputable section
namespace Rotating
open Filter Topology
variable {E Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def glued (A : E ≃L[ℝ] Z) (J : H →L[ℝ] Z) (K : E →L[ℝ] H)
    (cancel : ∀ f, K (A.symm (J f)) = 0) : (E × H) ≃L[ℝ] (Z × H) where
  toFun x := (A x.1 - J x.2, K x.1 + x.2)
  invFun y := (A.symm (y.1 + J (y.2 - K (A.symm y.1))), y.2 - K (A.symm y.1))
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' c x := by
    simp [smul_sub, smul_add]
  left_inv x := by
    simp only [map_sub, A.symm_apply_apply, cancel, sub_zero]
    rw [add_sub_cancel_left, J.map_add, add_sub_cancel_left, sub_add_cancel, A.symm_apply_apply]
  right_inv y := by
    simp only [A.apply_symm_apply, add_sub_cancel_right, map_add, cancel, add_zero]
    rw [add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem glued_source (A : E ≃L[ℝ] Z) (J : H →L[ℝ] Z) (K : E →L[ℝ] H)
    (cancel : ∀ f, K (A.symm (J f)) = 0)
    (b : Z) (hb : K (A.symm b) = 0) :
    (glued A J K cancel).symm (b,0) = (A.symm b,0) := by
  apply (glued A J K cancel).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (b,(0 : H)) = (A (A.symm b) - J 0, K (A.symm b) + 0)
  simp [hb]

/-- Precondition a bounded perturbation by the exact inverse. -/
theorem eventually_invertible [CompleteSpace E] {ι : Type*} {l : Filter ι}
    (A : E ≃L[ℝ] Z) (B : ι → E →L[ℝ] Z)
    (h : Tendsto B l (𝓝 (A : E →L[ℝ] Z))) :
    ∀ᶠ i in l, Function.Bijective (B i) := by
  have hh : Tendsto (fun i => (A.symm : Z →L[ℝ] E).comp (B i)) l (𝓝 1) := by

    have hc : Continuous (fun b : E →L[ℝ] Z => (A.symm : Z →L[ℝ] E).comp b) := (ContinuousLinearMap.compL ℝ E Z E (A.symm : Z →L[ℝ] E)).continuous
    have he : (A.symm : Z →L[ℝ] E).comp (A : E →L[ℝ] Z) = 1 := by ext x; simp
    rw [← he]
    exact (hc.tendsto _).comp h
  filter_upwards [hh.eventually (Units.isOpen.mem_nhds (isUnit_one : IsUnit (1 : E →L[ℝ] E)))] with i hi
  obtain ⟨u,hu⟩ := (show IsUnit ((A.symm : Z →L[ℝ] E).comp (B i)) from hi)
  have hbij : Function.Bijective (u.val : E → E) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨u.inv,fun x => ?_,fun x => ?_⟩
    · change (u.inv * u.val) x = x
      rw [u.inv_val]; rfl
    · change (u.val * u.inv) x = x
      rw [u.val_inv]; rfl
  have hEq : ⇑(B i) = A ∘ u.val := by funext x; simp [hu]
  rw [hEq]
  exact A.bijective.comp hbij

end Rotating


