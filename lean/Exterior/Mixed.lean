import Exterior.Family
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
namespace Rotating
open Filter Topology Metric
open scoped NNReal
variable {X W U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- Here x contains shape, auxiliary rotation and collar translations.
w contains the inverse radius and the separated error operator. -/
theorem mixed_control {u : X × W → U} {x : X} {w : W}
    (ha : AnalyticAt ℝ u (x,w)) (j : ℕ) :
    ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧ ∀ a ∈ ball x δ, ∀ t ∈ ball w δ,
      dist (iteratedFDeriv ℝ j u (a,t)) (iteratedFDeriv ℝ j u (a,w)) ≤
        (C : ℝ) * dist t w := by
  have hc : ContDiffAt ℝ (1 + j) u (x,w) := ha.contDiffAt
  have hd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j u) (x,w) :=
    hc.iteratedFDeriv_right le_rfl
  obtain ⟨C,S,hs,hl⟩ := hd.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hsub⟩ := (Metric.nhds_basis_ball (x := (x,w))).mem_iff.mp hs
  refine ⟨δ,C,hδ,?_⟩
  intro a ha' t ht
  have hp (z : W) (hz : z ∈ ball w δ) : (a,z) ∈ S := by
    apply hsub
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ha' hz
  simpa [Prod.dist_eq] using hl.dist_le_mul _ (hp t ht) _ (hp w (mem_ball_self hδ))

theorem shape_limit {u : X × W → U} {x : X} {w : W}
    (ha : AnalyticAt ℝ u (x,w)) {t : ℕ → W} (ht : Tendsto t atTop (𝓝 w)) :
    Tendsto (fun z : ℕ × X => u (z.2,t z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (u (x,w))) ∧
    Tendsto (fun z : ℕ × X => fderiv ℝ (fun a => u (a,t z.1)) z.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (fderiv ℝ (fun a => u (a,w)) x)) := by
  let L := ContinuousLinearMap.inl ℝ X W
  have hp : Tendsto (fun z : ℕ × X => (z.2,t z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (x,w)) :=
    tendsto_snd.prodMk_nhds (ht.comp tendsto_fst)
  have he (a : X) (v : W) (h : AnalyticAt ℝ u (a,v)) :
      fderiv ℝ (fun b => u (b,v)) a = (fderiv ℝ u (a,v)).comp L := by
    have hd : HasFDerivAt (fun b : X => (b,v)) L a :=
      (hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const v a)
    exact (h.hasStrictFDerivAt.hasFDerivAt.comp a hd).fderiv
  refine ⟨ha.continuousAt.tendsto.comp hp,?_⟩
  rw [he _ _ ha]
  have hc : Continuous (fun A : X × W →L[ℝ] U => A.comp L) := by
    exact ((ContinuousLinearMap.compL ℝ X (X × W) U).flip L).continuous
  apply ((hc.tendsto _).comp (ha.fderiv.continuousAt.tendsto.comp hp)).congr'
  filter_upwards [hp.eventually ha.eventually_analyticAt] with z hz
  exact (he _ _ hz).symm

end Rotating
