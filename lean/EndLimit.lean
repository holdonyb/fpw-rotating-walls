import EndTower
import Exterior.Assembly

noncomputable section
namespace Rotating.EndTrace
open FPW FPW.ModeBanach FPW.StripPacked Metric Filter Topology
open scoped NNReal

variable {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

def jet (F : Space × W → Space) (p : Space × W) :=
  (F p,fderiv ℝ (fun x => F (x,p.2)) p.1)

theorem uniform_jet {x : Space} {w : W} {F : Space × W → Space}
    (ha : AnalyticAt ℝ F (x,w)) :
    ∃ (δ : ℝ) (M : ℝ≥0), 0 < δ ∧
      ∀ a ∈ ball x δ, ∀ t ∈ ball w δ, dist (jet F (a,t)) (jet F (a,w)) ≤ M * dist t w := by
  let L := ContinuousLinearMap.inl ℝ Space W
  let C := (ContinuousLinearMap.compL ℝ Space (Space × W) Space).flip L
  have h : AnalyticAt ℝ (jet F) (x,w) := by
    apply (ha.prod ((C.analyticAt _).comp ha.fderiv)).congr
    filter_upwards [ha.eventually_analyticAt] with p hp
    have hd : HasFDerivAt (fun b : Space => (b,p.2)) L p.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have he := (hp.hasStrictFDerivAt.hasFDerivAt.comp p.1 hd).fderiv
    exact Prod.ext rfl he.symm
  obtain ⟨M,S,hS,hb⟩ := h.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hd⟩ := (nhds_basis_ball (x := (x,w))).mem_iff.mp hS
  refine ⟨δ,M,hδ,?_⟩
  intro a ha' t ht
  have hsub (v : W) (hv : v ∈ ball w δ) : (a,v) ∈ S :=
    hd (by rw [mem_ball,Prod.dist_eq]; exact max_lt ha' hv)
  simpa [Prod.dist_eq] using hb.dist_le_mul _ (hsub t ht) _ (hsub w (mem_ball_self hδ))

def data {L : ℝ} (s : ℕ) (T : U →L[ℝ] StripEndpoint)
    (u : (Space × W) × Point 2 → U) (g : Space × W → Frame)
    (v b : Space × W → StripPacked (2*L)) (p : Space × W) : Inputs L :=
  (v p,b p,tower (g p) (collar T u p) s [])

theorem projected_limit {s K : ℕ} {L : ℝ} (hL : 0 < L) (hs : 1 ≤ s) (c : ℝ)
    {x : Space} {w : W} {g : Space × W → Frame}
    {u : (Space × W) × Point 2 → U} (T : U →L[ℝ] StripEndpoint)
    {v b : Space × W → StripPacked (2*L)}
    (hg : ∀ q, q < s+1 → ∀ i, AnalyticAt ℝ (fun a => g a q i) (x,w))
    (hu : AnalyticAt ℝ u ((x,w),0)) (hv : AnalyticAt ℝ v (x,w)) (hb : AnalyticAt ℝ b (x,w))
    (adm : Admissible (by linarith : 0 < 2*L) hs K (v (x,w))) :
    let p := data (L := L) (s+1) T u g v b
    let F := observe hL hs K c ∘ p
    AnalyticAt ℝ p (x,w) ∧ AnalyticAt ℝ F (x,w) ∧
    ∃ (δ : ℝ) (M : ℝ≥0), 0 < δ ∧
      ∀ a ∈ ball x δ, ∀ t ∈ ball w δ, dist (jet F (a,t)) (jet F (a,w)) ≤ M * dist t w := by
  intro p F
  have hp : AnalyticAt ℝ p (x,w) :=
    hv.prod (hb.prod (collar_analytic hg hu T))
  have hf : AnalyticAt ℝ F (x,w) :=
    (observe_analytic hL hs K c (p (x,w)) adm).comp hp
  exact ⟨hp,hf,uniform_jet hf⟩

end Rotating.EndTrace
#print axioms Rotating.EndTrace.projected_limit