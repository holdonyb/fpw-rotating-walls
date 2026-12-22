import Rotating.Glue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace Rotating
open Filter Topology Metric
open scoped NNReal
variable {E Z X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The separated propagation operator itself is an independent
parameter. No derivative in the rotation radius is required. -/
def coupled (J : H →L[ℝ] Z) (A : E →L[ℝ] Z) (K : E →L[ℝ] H) :
    E × H →L[ℝ] Z × H :=
  let L := ContinuousLinearMap.fst ℝ E H
  let R := ContinuousLinearMap.snd ℝ E H
  (A.comp L - J.comp R).prod (K.comp L + R)

theorem coupled_analytic (J : H →L[ℝ] Z) {A : X → E →L[ℝ] Z} {K : X → E →L[ℝ] H}
    {x : X} (ha : AnalyticAt ℝ A x) (hk : AnalyticAt ℝ K x) :
    AnalyticAt ℝ (fun y => coupled J (A y) (K y)) x := by
  let L := ContinuousLinearMap.fst ℝ E H
  let R := ContinuousLinearMap.snd ℝ E H
  have h1 : AnalyticAt ℝ (fun y => (A y).comp L - J.comp R) x :=
    (((ContinuousLinearMap.compL ℝ (E × H) E Z).analyticAt_bilinear _).comp₂
      ha analyticAt_const).sub analyticAt_const
  have h2 : AnalyticAt ℝ (fun y => (K y).comp L + R) x :=
    (((ContinuousLinearMap.compL ℝ (E × H) E H).analyticAt_bilinear _).comp₂
      hk analyticAt_const).add analyticAt_const
  let P : ((E × H →L[ℝ] Z) × (E × H →L[ℝ] H)) →L[ℝ] (E × H →L[ℝ] Z × H) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E × H) (F := Z) (G := H) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact (P.analyticAt _).comp (h1.prod h2)

theorem coupled_family [CompleteSpace E] [CompleteSpace H]
    {A : X → E →L[ℝ] Z} {K : X → E →L[ℝ] H} {b : X → Z}
    (J : H →L[ℝ] Z) {x : X} (a : E ≃L[ℝ] Z) (he : A x = a.toContinuousLinearMap)
    (ha : AnalyticAt ℝ A x) (hk : AnalyticAt ℝ K x) (hb : AnalyticAt ℝ b x)
    (cancel : ∀ f, K x (a.symm (J f)) = 0) (init : K x (a.symm (b x)) = 0) :
    ∃ u : X → E × H, AnalyticAt ℝ u x ∧ u x = (a.symm (b x),0) ∧
      ∀ᶠ y in 𝓝 x, A y (u y).1 - J (u y).2 = b y ∧
        K y (u y).1 + (u y).2 = 0 ∧ Function.Bijective (coupled J (A y) (K y)) := by
  let G := glued a J (K x) cancel
  have hG : coupled J (A x) (K x) = G.toContinuousLinearMap := by rw [he]; rfl
  have hc := coupled_analytic J ha hk
  have hc' := hc.continuousAt.tendsto
  rw [hG] at hc'
  obtain ⟨u,hu,hs⟩ := analytic_solve G hc (hb.prod (analyticAt_const (v := (0:H)))) hG
  have hz := hs.self_of_nhds
  rw [hG] at hz
  have hu0 : u x = (a.symm (b x),0) := by
    rw [← glued_source a J (K x) cancel (b x) init]
    exact G.eq_symm_apply.mpr hz
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [hs,eventually_invertible G _ hc'] with y hy hi
  exact ⟨congrArg Prod.fst hy,congrArg Prod.snd hy,hi⟩
end Rotating
