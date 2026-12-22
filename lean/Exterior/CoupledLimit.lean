import Exterior.Assembly

noncomputable section
namespace Rotating
open Filter Topology FPW.ModeBanach FPW.StripPacked
variable {E Z W H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Use the frozen planar solve only on the slice w. The remaining
parameters may include an arbitrary operator perturbation of the two
separated rings. The realization hypothesis concerns solutions of the
linear system and requires no differentiability or convergence of them. -/
theorem coupled_collision {n s K : ℕ} {k L c : ℝ} {d : Point n}
    (hL : 0 < L) (hs : 1 ≤ s) (hc : c ≠ 0)
    (x : Space) (w : W) (t : ℕ → W) (ht : Tendsto t atTop (𝓝 w))
    (A : Space × W → E →L[ℝ] Z) (B : Space × W → E →L[ℝ] H)
    (b : Space × W → Z) (J : H →L[ℝ] Z)
    (a : E ≃L[ℝ] Z) (he : A (x,w) = a.toContinuousLinearMap)
    (ha : AnalyticAt ℝ A (x,w)) (hb : AnalyticAt ℝ b (x,w)) (hB : AnalyticAt ℝ B (x,w))
    (cancel : ∀ f, B (x,w) (a.symm (J f)) = 0)
    (init : B (x,w) (a.symm (b (x,w))) = 0)
    (readout : (Space × W) × (E × H) → Inputs L)
    (hr : AnalyticAt ℝ readout ((x,w),(a.symm (b (x,w)),0)))
    (p : Space → Inputs L)
    (planar : ∀ᶠ g in 𝓝 x, ∀ y : E, A (g,w) y = b (g,w) →
      B (g,w) y = 0 ∧ readout ((g,w),(y,0)) = p g)
    (adm : Admissible (by linarith : 0 < 2*L) hs K (p x).1)
    (hz : observe hL hs K c (p x) = 0)
    (D : Space ≃L[ℝ] Space)
    (reg : HasFDerivAt (fun g => observe hL hs K c (p g)) D.toContinuousLinearMap x)
    (phys : ∀ᶠ z : ℕ × Space in atTop ×ˢ 𝓝 x, ∀ y : E × H,
      A (z.2,t z.1) y.1 - J y.2 = b (z.2,t z.1) →
      B (z.2,t z.1) y.1 + y.2 = 0 → ∃ v : Trial k d hL hs K,
        readout ((z.2,t z.1),y) = (v.column.coeff,v.column.low,v.column.outer)) :
    collision k d := by
  obtain ⟨u,hu,hu0,hsol⟩ := coupled_family J a he ha hB hb cancel init
  let q := fun v => readout (v,u v)
  have hq : AnalyticAt ℝ q (x,w) := by
    rw [← hu0] at hr
    exact AnalyticAt.comp (f := fun v => (v,u v)) hr (analyticAt_id.prod hu)
  have h0 : Tendsto (fun g => (g,w)) (𝓝 x) (𝓝 (x,w)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hi := h0.eventually (eventually_invertible a A (by
    rw [← he]
    exact ha.continuousAt.tendsto))
  have hid : (fun g => q (g,w)) =ᶠ[𝓝 x] p := by
    filter_upwards [planar,hi,h0.eventually hsol] with g hg hi' h
    obtain ⟨y,hy⟩ := hi'.surjective (b (g,w))
    obtain ⟨hz',hread⟩ := hg y hy
    have eq : u (g,w) = (y,0) := by
      apply h.2.2.injective
      change (A (g,w) (u (g,w)).1 - J (u (g,w)).2,
          B (g,w) (u (g,w)).1 + (u (g,w)).2) =
        (A (g,w) y - J 0,B (g,w) y + 0)
      rw [h.1,h.2.1,hy,hz',map_zero,sub_zero,zero_add]
    change readout ((g,w),u (g,w)) = p g
    rw [eq,hread]
  have eq : q (x,w) = p x := hid.self_of_nhds
  have hreg : HasFDerivAt (fun g => observe hL hs K c (q (g,w))) D.toContinuousLinearMap x := by
    apply reg.congr_of_eventuallyEq
    filter_upwards [hid] with g hg using congrArg (observe hL hs K c) hg
  refine analytic_collision hL hs hc x w q hq (by rw [eq]; exact adm)
    (by rw [eq]; exact hz) D hreg t ht ?_
  have ht' : Tendsto (fun z : ℕ × Space => (z.2,t z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (x,w)) :=
    tendsto_snd.prodMk_nhds (ht.comp tendsto_fst)
  filter_upwards [phys,ht'.eventually hsol] with z hv hu'
  exact hv _ hu'.1 hu'.2.1

end Rotating
