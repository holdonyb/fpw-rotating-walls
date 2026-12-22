import DiskProfile

noncomputable section
namespace Rotating.Shell.Annuli
open FPW FPW.ModeBanach FPW.StripPacked EndTrace Metric Filter Topology

variable (r : Annuli) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

abbrev Turn := ℝ × r.Params

def turnShift : ((Space × r.Turn) × Point 2) →L[ℝ] (((Space × ℝ) × Point 2) × r.Params) :=
  let P := ContinuousLinearMap.fst ℝ (Space × r.Turn) (Point 2)
  let G := (ContinuousLinearMap.fst ℝ Space r.Turn).comp P
  let H := ContinuousLinearMap.snd ℝ (Space × r.Turn) (Point 2)
  let K := (ContinuousLinearMap.snd ℝ Space r.Turn).comp P
  let A := (ContinuousLinearMap.fst ℝ ℝ r.Params).comp K
  let B := (ContinuousLinearMap.snd ℝ ℝ r.Params).comp K
  ((G.prod A).prod H).prod B

/-- The energy input can include an analytic incident lifting and a fixed
normalization. The endpoint trace is taken only at order zero. -/
theorem turn_limit {s K n : ℕ} (hn : 3 ≤ n)
    {L : ℝ} (hL : 0 < L) (hs : 1 ≤ s) (c : ℝ)
    {x : Space} {g : Space × r.Turn → Frame}
    {u : ((Space × ℝ) × Point 2) × r.Params → U} (T : U →L[ℝ] StripEndpoint)
    (P : U →L[ℝ] StripPacked (2*L)) {v : Space × r.Turn → StripPacked (2*L)}
    (hg : ∀ q, q < s+1 → ∀ i, AnalyticAt ℝ (fun a => g a q i) (x,0,r.base))
    (hu : AnalyticAt ℝ u (((x,0),0),r.base)) (hv : AnalyticAt ℝ v (x,0,r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hs K (v (x,0,r.base))) :
    let b := fun p : Space × r.Turn => P (u (((p.1,p.2.1),0),p.2.2))
    let q := data (L := L) (s+1) T (u ∘ r.turnShift) g v b
    let F := observe hL hs K c ∘ q
    AnalyticAt ℝ q (x,0,r.base) ∧ AnalyticAt ℝ F (x,0,r.base) ∧
    ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ a ∈ ball x δ,
      dist (jet F (a,0,r.physical hn R)) (jet F (a,0,r.base)) ≤ C / Real.sqrt R := by
  intro b q F
  have h1 : AnalyticAt ℝ (u ∘ r.turnShift) ((x,0,r.base),0) :=
    AnalyticAt.comp (f := r.turnShift) hu (r.turnShift.analyticAt _)
  have h2 : AnalyticAt ℝ b (x,0,r.base) := by
    have h : AnalyticAt ℝ (fun p : Space × r.Turn => (p,(0:Point 2))) (x,0,r.base) :=
      analyticAt_id.prod analyticAt_const
    exact (P.analyticAt _).comp (h1.comp (f := fun p => (p,(0:Point 2))) h)
  obtain ⟨hq,hf,δ,M,hδ,h⟩ := projected_limit hL hs c T hg h1 hv h2 adm
  obtain ⟨C,hC,hb⟩ := r.radius_bound hn
  refine ⟨hq,hf,δ,M*C,hδ,?_⟩
  filter_upwards [hb,(r.radius_limit hn).eventually (ball_mem_nhds _ hδ)] with R hR hr
  intro a ha
  rw [mul_div_assoc]
  have he : dist ((0:ℝ),r.physical hn R) ((0:ℝ),r.base) =
      dist (r.physical hn R) r.base := by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  have hb' : ((0:ℝ),r.physical hn R) ∈ ball ((0:ℝ),r.base) δ := by
    rwa [mem_ball,he]
  have hh := h a ha _ hb'
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hR M.coe_nonneg)

end Rotating.Shell.Annuli
#print axioms Rotating.Shell.Annuli.turn_limit