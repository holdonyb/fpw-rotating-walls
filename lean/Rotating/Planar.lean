import Rotating.Glue
import Mathlib.Analysis.Normed.Operator.Banach

/-! Nondegeneracy at a finite feedback solution by convergence of the
full derivative. No derivative of the implicit wall map is needed. -/
noncomputable section
namespace Rotating
open Filter Topology

variable {X V Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem finite_feedback {ι : Type*} {l : Filter ι}
    {F : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ F (0,v₀))
    (href : HasFDerivAt (fun x => F (x,v₀)) A.toContinuousLinearMap 0)
    {x : ι → X} {v : ι → X → V} {D : ι → X →L[ℝ] V}
    (hx : Tendsto x l (𝓝 0)) (hv : Tendsto (fun i => v i (x i)) l (𝓝 v₀))
    (hd : Tendsto D l (𝓝 0))
    (hsol : ∀ᶠ i in l, F (x i,v i (x i)) = 0 ∧ HasFDerivAt (v i) (D i) (x i)) :
    ∀ᶠ i in l, F (x i,v i (x i)) = 0 ∧ ∃ B : X ≃L[ℝ] Y,
      HasFDerivAt (fun g => F (g,v i g)) B.toContinuousLinearMap (x i) := by
  let J := ContinuousLinearMap.inl ℝ X V
  let I := ContinuousLinearMap.id ℝ X
  let K := ContinuousLinearMap.inr ℝ X V
  let P := fun i => (x i,v i (x i))
  have hp : Tendsto P l (𝓝 (0,v₀)) := hx.prodMk_nhds hv
  have hJ : HasFDerivAt (fun g : X => (g,v₀)) J 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0:X)).prodMk (hasFDerivAt_const v₀ 0)
  have hA : (fderiv ℝ F (0,v₀)).comp J = A.toContinuousLinearMap :=
    (ha.hasStrictFDerivAt.hasFDerivAt.comp 0 hJ).unique href
  let L := fun i => J + K.comp (D i)
  have hL : Tendsto L l (𝓝 J) := by
    have hc := (ContinuousLinearMap.compL ℝ X V (X × V) K).continuous
    have ht := (tendsto_const_nhds (x := J)).add ((hc.tendsto 0).comp hd)
    rw [map_zero, add_zero] at ht
    exact ht
  have hcont : Continuous (fun p : ((X × V) →L[ℝ] Y) × (X →L[ℝ] X × V) =>
      (ContinuousLinearMap.compL ℝ X (X × V) Y p.1) p.2) := by fun_prop
  have ht := (hcont.tendsto _).comp
    ((ha.fderiv.continuousAt.tendsto.comp hp).prodMk_nhds hL)
  change Tendsto (fun i => (fderiv ℝ F (P i)).comp (L i)) l
    (𝓝 ((fderiv ℝ F (0,v₀)).comp J)) at ht
  rw [hA] at ht
  filter_upwards [hsol,hp.eventually ha.eventually_analyticAt,eventually_invertible A _ ht]
    with i hi hf hb
  let T := (fderiv ℝ F (P i)).comp (L i)
  let e := LinearEquiv.ofBijective T.toLinearMap hb
  refine ⟨hi.1,e.toContinuousLinearEquivOfContinuous T.continuous,?_⟩
  have he : L i = I.prod (D i) := by
    ext g <;> simp [L,I,J,K]
  have h : HasFDerivAt (fun g => (g,v i g)) (L i) (x i) := by
    rw [he]
    exact (hasFDerivAt_id (𝕜 := ℝ) _).prodMk hi.2
  exact hf.hasStrictFDerivAt.hasFDerivAt.comp (x i) h

end Rotating
