import Rotating.Critical

/-! A limit theorem with no derivative estimates in the output space as
hypotheses. The three incoming data are the real coefficient, the observed
low modes and the terminal trace. -/
noncomputable section
namespace Rotating
open Filter Topology Set Metric FPW.ModeBanach FPW.StripPacked

theorem eventual_collision {n s K : ℕ} {k c L : ℝ} {d : Point n}
    (hL : 0 < L) (hs : 1 ≤ s) (hc : c ≠ 0)
    (x : Space) (p : Inputs L)
    (ha : Admissible (by linarith : 0 < 2*L) hs K p.1)
    (hz : observe hL hs K c p = 0)
    (B : Space →L[ℝ] Inputs L) (A : Space ≃L[ℝ] Space)
    (regular : (fderiv ℝ (observe hL hs K c) p).comp B = A.toContinuousLinearMap)
    (q : ℕ → Space → Inputs L) (D : ℕ × Space → Space →L[ℝ] Inputs L)
    (hq : Tendsto (fun z : ℕ × Space => q z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 p))
    (hd : Tendsto D (atTop ×ˢ 𝓝 x) (𝓝 B))
    (phys : ∀ᶠ z : ℕ × Space in atTop ×ˢ 𝓝 x,
      HasFDerivAt (q z.1) (D z) z.2 ∧
      ∃ t : Trial k d hL hs K, q z.1 z.2 = (t.column.coeff,t.column.low,t.column.outer)) :
    collision k d := by
  let G := observe hL hs K c
  have hg : AnalyticAt ℝ G p := observe_analytic hL hs K c p ha
  have ht := transport_derivative hg hq hd
  rw [regular] at ht
  obtain ⟨r,hr,hbound⟩ := uniform_ball (A := A) ht
  have good := phys.and (hq.eventually hg.eventually_analyticAt)
  obtain ⟨a,ha',b,hb,hsub⟩ := Filter.mem_prod_iff.mp good
  obtain ⟨δ,hδ,hball⟩ := nhds_basis_closedBall.mem_iff.mp hb
  let R := min r δ
  have hR : 0 < R := lt_min hr hδ
  have hpair : Tendsto (fun i : ℕ => (i,x)) atTop (atTop ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hres := A.symm.continuous.continuousAt.tendsto.comp
    (hg.continuousAt.tendsto.comp (hq.comp hpair))
  have hzero : A.symm (G p) = 0 := by rw [show G p = 0 from hz, map_zero]
  rw [hzero] at hres
  have hsmall := hres.norm.eventually (gt_mem_nhds (show ‖(0 : Space)‖ < R / 2 by
    rw [norm_zero]; exact half_pos hR))
  obtain ⟨i,hi,hbnd,hsm⟩ := ((eventually_mem_set.mpr ha').and (hbound.and hsmall)).exists
  have H (y : Space) (hy : y ∈ closedBall x R) :=
    hsub (show (i,y) ∈ a ×ˢ b from ⟨hi,hball (closedBall_subset_closedBall (min_le_right _ _) hy)⟩)
  have hder (y : Space) (hy : y ∈ closedBall x R) :
      HasFDerivAt (G ∘ q i) ((fderiv ℝ G (q i y)).comp (D (i,y))) y :=
    (H y hy).2.hasStrictFDerivAt.hasFDerivAt.comp y (H y hy).1.1
  refine collision_of_trials (hL := hL) (hs := hs) (K := K) hc A (G ∘ q i) x R hR ?_
    (le_of_lt hsm) (fun y hy => (hder y hy).differentiableAt) ?_
  · intro y hy
    obtain ⟨t,he⟩ := (H y hy).1.2
    refine ⟨t,?_⟩
    change G (q i y) = _
    rw [he]
    rfl
  · intro y hy
    rw [(hder y hy).fderiv]
    exact hbnd y (closedBall_subset_closedBall (min_le_left _ _) hy)

end Rotating
