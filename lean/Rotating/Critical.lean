import Rotating.Reduction

/-! Pass to the exact width from the three pieces of data only.
Joint convergence at (infinity, base shape) suffices. -/
noncomputable section
namespace Rotating
open Filter Topology Set Metric FPW FPW.ModeBanach FPW.StripPacked FPW.WallProjection
variable {L : ℝ} {s : ℕ}

abbrev Inputs (L : ℝ) := StripPacked (2*L) × StripPacked (2*L) × StripEndpoint

def observe (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (c : ℝ) (p : Inputs L) : Space :=
  traceMap hL (s+1) c (solution (by linarith) hs K p.1 p.2.1 p.2.2)

theorem observe_analytic (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) (c : ℝ)
    (p : Inputs L) (hv : Admissible (by linarith : 0 < 2*L) hs K p.1) :
    AnalyticAt ℝ (observe hL hs K c) p := by
  have tail := (ContinuousLinearMap.snd ℝ (StripPacked (2*L))
    (StripPacked (2*L) × StripEndpoint)).analyticAt p
  have second := ((ContinuousLinearMap.fst ℝ (StripPacked (2*L)) StripEndpoint).analyticAt p.2).comp tail
  have high := highSolution_joint_analyticAt (by linarith : 0 < 2*L) hs K p
    (hv.small.trans (by norm_num))
  exact ((traceMap hL (s+1) c).analyticAt _).comp (second.add high)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem transport_derivative {ι : Type*} {l : Filter ι} {G : U → Space}
    {p : U} (hG : AnalyticAt ℝ G p) {u : ι → U} {D : ι → Space →L[ℝ] U}
    {B : Space →L[ℝ] U} (hu : Tendsto u l (𝓝 p)) (hd : Tendsto D l (𝓝 B)) :
    Tendsto (fun i => (fderiv ℝ G (u i)).comp (D i)) l (𝓝 ((fderiv ℝ G p).comp B)) := by
  have ha := hG.fderiv.continuousAt.tendsto.comp hu
  have hc : Continuous (fun p : (U →L[ℝ] Space) × (Space →L[ℝ] U) =>
      (ContinuousLinearMap.compL ℝ Space U Space p.1) p.2) := by fun_prop
  exact (hc.tendsto _).comp (ha.prodMk_nhds hd)

theorem uniform_ball {ι : Type*} {l : Filter ι} {x : Space}
    {A : Space ≃L[ℝ] Space} {D : ι × Space → Space →L[ℝ] Space}
    (hD : Tendsto D (l ×ˢ 𝓝 x) (𝓝 A.toContinuousLinearMap)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ∀ y ∈ closedBall x r,
      ‖ContinuousLinearMap.id ℝ Space - A.symm.toContinuousLinearMap.comp (D (i,y))‖ ≤ 1/2 := by
  let T := ContinuousLinearMap.compL ℝ Space Space Space A.symm.toContinuousLinearMap
  have h1 : T A.toContinuousLinearMap = ContinuousLinearMap.id ℝ Space := by apply ContinuousLinearMap.ext; intro v; exact A.symm_apply_apply v
  have hh := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ Space)).sub
    ((T.continuous.tendsto _).comp hD)
  rw [h1, sub_self] at hh
  have hsmall := hh.norm.eventually (gt_mem_nhds (show ‖(0 : Space →L[ℝ] Space)‖ < 1/2 by
    rw [norm_zero]; norm_num))
  obtain ⟨a,ha,b,hb,hsub⟩ := Filter.mem_prod_iff.mp hsmall
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp hb
  refine ⟨r,hr,?_⟩
  filter_upwards [ha] with i hi
  intro y hy
  exact le_of_lt (hsub (show (i,y) ∈ a ×ˢ b from ⟨hi,hball hy⟩))

end Rotating

