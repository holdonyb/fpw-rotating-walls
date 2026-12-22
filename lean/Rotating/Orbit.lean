import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.Constructions

/-! The shift orbit only needs to be continuous. Invert (F(g,t),t)
once, at the final finite-radius solution. -/
noncomputable section
namespace Rotating
open Filter Topology
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def triangular (D : X × ℝ →L[ℝ] Y) (A : X ≃L[ℝ] Y)
    (h : ∀ x, D (x,0) = A x) : (X × ℝ) ≃L[ℝ] (Y × ℝ) where
  toFun p := (D p, p.2)
  invFun p := (A.symm (p.1 - D (0,p.2)), p.2)
  map_add' p q := Prod.ext (map_add D p q) rfl
  map_smul' c p := Prod.ext (map_smul D c p) rfl
  left_inv := by
    rintro ⟨x,t⟩
    apply Prod.ext
    · change A.symm (D (x,t) - D (0,t)) = x
      rw [← map_sub, Prod.mk_sub_mk, sub_zero, sub_self, h, A.symm_apply_apply]
    · rfl
  right_inv := by
    rintro ⟨y,t⟩
    have split (x : X) : D (x,t) = A x + D (0,t) := by rw [← h, ← map_add]; simp
    exact Prod.ext (show D (A.symm (y - D (0,t)),t) = y by
      rw [split, A.apply_symm_apply, sub_add_cancel]) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem analytic_orbit [CompleteSpace X] {F : X × ℝ → Y} {g : ℝ → X}
    (hc : ContinuousAt g 0) (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), F (g t,t) = 0)
    (hF : AnalyticAt ℝ F (g 0,0)) (A : X ≃L[ℝ] Y)
    (hA : HasFDerivAt (fun x => F (x,0)) A.toContinuousLinearMap (g 0)) :
    AnalyticAt ℝ g 0 := by
  let p := (g 0,(0:ℝ))
  let D := fderiv ℝ F p
  have hin : HasFDerivAt (fun x : X => (x,(0:ℝ))) (ContinuousLinearMap.inl ℝ X ℝ) (g 0) :=
    (hasFDerivAt_id (𝕜 := ℝ) (g 0)).prodMk (hasFDerivAt_const (0:ℝ) (g 0))
  have he : D.comp (ContinuousLinearMap.inl ℝ X ℝ) = A.toContinuousLinearMap :=
    (hF.hasStrictFDerivAt.hasFDerivAt.comp (g 0) hin).unique hA
  let B := triangular D A (fun x => DFunLike.congr_fun he x)
  let H : X × ℝ → Y × ℝ := fun z => (F z,z.2)
  have ha : AnalyticAt ℝ H p := hF.prod ((ContinuousLinearMap.snd ℝ X ℝ).analyticAt _)
  have hd : HasStrictFDerivAt H B.toContinuousLinearMap p :=
    hF.hasStrictFDerivAt.prodMk hasStrictFDerivAt_snd
  let ψ := hd.localInverse H B p
  have hi : AnalyticAt ℝ ψ (H p) :=
    (hd.toOpenPartialHomeomorph H).analyticAt_symm' (i := B)
      hd.mem_toOpenPartialHomeomorph_source ha hd.hasFDerivAt.fderiv
  have hb : H p = (0,0) := Prod.ext hzero.self_of_nhds rfl
  rw [hb] at hi
  have hj : AnalyticAt ℝ (fun t : ℝ => (ψ (0,t)).1) 0 :=
    ((ContinuousLinearMap.fst ℝ X ℝ).analyticAt _).comp
      (hi.comp ((ContinuousLinearMap.inr ℝ Y ℝ).analyticAt 0))
  have ht : Tendsto (fun t => (g t,t)) (𝓝 0) (𝓝 p) := hc.tendsto.prodMk_nhds tendsto_id
  apply hj.congr
  filter_upwards [hzero, ht.eventually hd.eventually_left_inverse] with t hz hl
  have eq : H (g t,t) = (0,t) := Prod.ext hz rfl
  change ψ (H (g t,t)) = (g t,t) at hl
  rw [eq] at hl
  exact congrArg Prod.fst hl

end Rotating
