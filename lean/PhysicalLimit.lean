import WeakSolve

noncomputable section
namespace Rotating.Shell.Annuli
open FPW FPW.ModeBanach FPW.StripPacked EndTrace Metric Filter Topology

variable (r : Annuli) {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

def shift : ((Space × r.Params) × Point 2) →L[ℝ] ((Space × Point 2) × r.Params) :=
  let P := ContinuousLinearMap.fst ℝ (Space × r.Params) (Point 2)
  let G := (ContinuousLinearMap.fst ℝ Space r.Params).comp P
  let H := ContinuousLinearMap.snd ℝ (Space × r.Params) (Point 2)
  let K := (ContinuousLinearMap.snd ℝ Space r.Params).comp P
  (G.prod H).prod K

/-- The energy input can include an analytic incident lifting and a fixed
normalization. The endpoint trace is taken only at order zero. -/
theorem critical_limit {s K n : ℕ} (hn : 3 ≤ n)
    {L : ℝ} (hL : 0 < L) (hs : 1 ≤ s) (c : ℝ)
    {x : Space} {g : Space × r.Params → Frame}
    {u : (Space × Point 2) × r.Params → U} (T : U →L[ℝ] StripEndpoint)
    (P : U →L[ℝ] StripPacked (2*L)) {v : Space × r.Params → StripPacked (2*L)}
    (hg : ∀ q, q < s+1 → ∀ i, AnalyticAt ℝ (fun a => g a q i) (x,r.base))
    (hu : AnalyticAt ℝ u ((x,0),r.base)) (hv : AnalyticAt ℝ v (x,r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hs K (v (x,r.base))) :
    let b := fun p : Space × r.Params => P (u ((p.1,0),p.2))
    let q := data (L := L) (s+1) T (u ∘ r.shift) g v b
    let F := observe hL hs K c ∘ q
    AnalyticAt ℝ q (x,r.base) ∧ AnalyticAt ℝ F (x,r.base) ∧
    ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ a ∈ ball x δ,
      dist (jet F (a,r.physical hn R)) (jet F (a,r.base)) ≤ C / Real.sqrt R := by
  intro b q F
  have h1 : AnalyticAt ℝ (u ∘ r.shift) ((x,r.base),0) :=
    AnalyticAt.comp (f := r.shift) hu (r.shift.analyticAt _)
  have h2 : AnalyticAt ℝ b (x,r.base) := by
    have h : AnalyticAt ℝ (fun p : Space × r.Params => (p,(0:Point 2))) (x,r.base) :=
      analyticAt_id.prod analyticAt_const
    exact (P.analyticAt _).comp (h1.comp (f := fun p => (p,(0:Point 2))) h)
  obtain ⟨hq,hf,δ,M,hδ,h⟩ := projected_limit hL hs c T hg h1 hv h2 adm
  obtain ⟨C,hC,hb⟩ := r.radius_bound hn
  refine ⟨hq,hf,δ,M*C,hδ,?_⟩
  filter_upwards [hb,(r.radius_limit hn).eventually (ball_mem_nhds _ hδ)] with R hR hr
  intro a ha
  rw [mul_div_assoc]
  exact (h a ha _ hr).trans (mul_le_mul_of_nonneg_left hR M.coe_nonneg)

end Rotating.Shell.Annuli
#print axioms Rotating.Shell.Annuli.critical_limit