import Rotating.Limit

/-! A local uniform estimate in the full trace norm, including the
operator norm of the derivative. The norm on a product is the maximum. -/
noncomputable section
namespace Rotating
open Filter Topology Metric FPW.ModeBanach
open scoped NNReal

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def firstOrder (G : U → Space) (z : U × (Space →L[ℝ] U)) :
    Space × (Space →L[ℝ] Space) :=
  (G z.1, (fderiv ℝ G z.1).comp z.2)

theorem firstOrder_analytic [CompleteSpace U] {G : U → Space} {p : U}
    (hg : AnalyticAt ℝ G p) (B : Space →L[ℝ] U) :
    AnalyticAt ℝ (firstOrder G) (p,B) := by
  have ha := (ContinuousLinearMap.fst ℝ U (Space →L[ℝ] U)).analyticAt (p,B)
  have hb := (ContinuousLinearMap.snd ℝ U (Space →L[ℝ] U)).analyticAt (p,B)
  have hc := hg.fderiv.comp (f := fun u : U × (Space →L[ℝ] U) => u.1) ha
  exact (hg.comp (f := fun u : U × (Space →L[ℝ] U) => u.1) ha).prod
    (((ContinuousLinearMap.compL ℝ Space U Space).analyticAt_bilinear _).comp₂ hc hb)

def withDerivative (q : Space → U) (x : Space) := (q x,fderiv ℝ q x)

theorem uniform_firstOrder [CompleteSpace U] {G : U → Space} {p : U}
    (ha : AnalyticAt ℝ G p) (B : Space →L[ℝ] U) :
    ∃ (δ : ℝ) (M : ℝ≥0), 0 < δ ∧
    ∀ q r : Space → U, ∀ x : Space,
      DifferentiableAt ℝ q x → DifferentiableAt ℝ r x →
      withDerivative q x ∈ ball (p,B) δ → withDerivative r x ∈ ball (p,B) δ →
      dist (withDerivative (G ∘ q) x)
        (withDerivative (G ∘ r) x) ≤
        (M : ℝ) * dist (withDerivative q x) (withDerivative r x) := by
  obtain ⟨M,S,hS,hl⟩ := (firstOrder_analytic ha B).hasStrictFDerivAt.exists_lipschitzOnWith
  have hout : ∀ᶠ z : U × (Space →L[ℝ] U) in 𝓝 (p,B),
      z ∈ S ∧ AnalyticAt ℝ G z.1 :=
    (eventually_mem_set.mpr hS).and (continuous_fst.continuousAt.tendsto.eventually
      ha.eventually_analyticAt)
  change {z : U × (Space →L[ℝ] U) | z ∈ S ∧ AnalyticAt ℝ G z.1} ∈ 𝓝 (p,B) at hout
  obtain ⟨δ,hδ,hh⟩ := (Metric.nhds_basis_ball (x := (p,B))).mem_iff.mp hout
  refine ⟨δ,M,hδ,?_⟩
  intro q r x hq hr hx hy
  have h1 : AnalyticAt ℝ G (q x) := (hh hx).2
  have h2 : AnalyticAt ℝ G (r x) := (hh hy).2
  change dist (withDerivative (G ∘ q) x) (withDerivative (G ∘ r) x) ≤ _
  unfold withDerivative
  rw [fderiv_comp x h1.differentiableAt hq, fderiv_comp x h2.differentiableAt hr]
  exact hl.dist_le_mul _ (hh hx).1 _ (hh hy).1

theorem uniform_critical_width {L : ℝ} {s K : ℕ} (hL : 0 < L) (hs : 1 ≤ s)
    (c : ℝ) (p : Inputs L) (B : Space →L[ℝ] Inputs L)
    (hv : FPW.StripPacked.Admissible (by linarith : 0 < 2*L) hs K p.1) :
    ∃ (δ : ℝ) (M : ℝ≥0), 0 < δ ∧
    ∀ q r : Space → Inputs L, ∀ x : Space,
      DifferentiableAt ℝ q x → DifferentiableAt ℝ r x →
      withDerivative q x ∈ ball (p,B) δ → withDerivative r x ∈ ball (p,B) δ →
      dist (withDerivative (observe hL hs K c ∘ q) x)
        (withDerivative (observe hL hs K c ∘ r) x) ≤
        (M : ℝ) * dist (withDerivative q x) (withDerivative r x) := by
  exact uniform_firstOrder (observe_analytic hL hs K c p hv) B

end Rotating
#print axioms Rotating.uniform_critical_width
