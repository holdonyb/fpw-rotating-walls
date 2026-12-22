import WarpProfiles
import RimRealization
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout)

open Solid
variable {r R : ℝ} {u g : Space} {q : Params} {n K : ℕ} {c : ℂ} {w : Wave 2}

theorem outside {X : Type} [TopologicalSpace X] {D : Set X} (hg : Good g) (q : Params)
    (H : X ≃ₜ Plane) (hD : D = H ⁻¹' l.body q a)
    {z : X} (hz : z ∉ closure D) (hm : ‖H z‖ < l.stage.radius) :
    H z ∈ (l.site hg).V q := by
  rw [site_V]
  rw [hD,← H.preimage_closure] at hz
  exact ⟨mem_ball_zero_iff.mpr hm,hz⟩

theorem cover {X : Type} [TopologicalSpace X] {D : Set X}
    (hg : Good g) (hu : Valid (center u))
    (H : X ≃ₜ Plane) (hD : D = H ⁻¹' l.body (center u) a)
    (z : X) (hz : z ∈ frontier D) :
    ‖H z‖ ≤ l.stage.c.rIn ∧ H z ∉ (l.site hg).V (center u) ∧
      ∃ (J : ℝ) (P : Surface J), Nonempty (Tube P l.stage.c.rIn (l.site hg).Ω
        ((l.site hg).V (center u)) (changeMap g (center u)) l.stage.δ) ∧
        ∀ᶠ y in 𝓝[Dᶜ] z, ∃ x ∈ Icc 0 J, ∃ t, P.P x t = H y := by
  obtain ⟨i,hi⟩ := l.cover_panel (u := u) (t := 0) hu H hD hz
  have hc : H z ∈ closure (l.body (center u) a) := by
    have h := frontier_subset_closure hz
    rw [hD,← H.preimage_closure] at h
    exact h
  refine ⟨(mem_closedBall_zero_iff.mp
    (l.body_bound _ ha (hab.le.trans hbA) hc)).trans l.stage.inner_start.le,
    ?_,l.gap i,l.surf u 0 i,⟨l.tube hg (u := u) (t := 0) hu i⟩,hi⟩
  rw [site_V]
  exact fun h => h.2 hc

theorem middle (hu : Valid (center u)) (hc : c ≠ 0)
    (p : Circle.Chart hL (show 1 ≤ 5 by decide) K)
    (hp : ∀ t, p.U L t = c * w ((mainSurface u 0).P L t))
    (z : XY) (hz : z ∈ frontier (l.profile (center u) b)) :
    z ∈ frontier (l.profile (center u) a) ∨ ‖xy z.1 z.2‖ ≤ l.stage.c.rIn ∧
      ∃ (t : ℝ) (d : ℂ), w (xy z.1 z.2) = d * p.U L t := by
  change z ∈ frontier (axes.toHomeomorph ⁻¹' l.body (center u) b) at hz
  rw [← axes.toHomeomorph.preimage_frontier,mem_preimage] at hz
  rcases l.shared _ hz with h|h
  · left
    change z ∈ frontier (axes.toHomeomorph ⁻¹' l.body (center u) a)
    rw [← axes.toHomeomorph.preimage_frontier]
    exact h
  right
  rw [← axes_xy]
  refine ⟨(mem_closedBall_zero_iff.mp (l.body_bound _ hb hbA
    (frontier_subset_closure hz))).trans l.stage.inner_start.le,?_⟩
  rw [l.border _ hb] at h
  obtain ⟨t,ht⟩ := h
  change place (center u) (circleMap 0 b t) = axes z at ht
  rw [← outer_circle,place_eq,hu.spec.1,
    act_plain _ (show L ∈ Icc 0 T from ⟨hL.le,by unfold T;linarith [hL]⟩)] at ht
  exact ⟨t,c⁻¹,by rw [hp,main_zero,ht,inv_mul_cancel_left₀ hc]⟩

theorem realizes (hg : Good g) (hu : Valid (center u))
    (hn : 3 ≤ n+2) {v : H (l.site hg).Ω} {j : (l.site hg).Inner}
    (h : (l.site hg).Physical n R (center u) v j w)
    (hc : c ≠ 0) (p : Circle.Chart hL (show 1 ≤ 5 by decide) K)
    (hp : ∀ t, p.U L t = c * w ((mainSurface u 0).P L t)) :
    Realizes hn R u p := by
  let S := l.stage
  have hf : S.radius < R := h.far
  have hd := S.gap.trans S.middle
  obtain ⟨f,d,hf',hd',ht⟩ := h.weak
  obtain ⟨hi,hj⟩ := l.prof_strict (center u)
  refine realizes_of_state hn S.rings.r S.c S.f rfl S.inner_end rfl rfl
    (hd.trans (S.high_lt.trans hf)) S.lo_pos S.lo_lt hd v w h.on_ring j h.link u p
    _ _ _ h.state (l.both_profiles hu) (l.prof_above _
      (lt_trans (show S.B < S.radius by unfold Stage.radius;linarith) hf))
    (l.prof_ne _) hi hj ((l.body_open _ _).preimage axes.continuous)
    ((l.site hg).op _) ((l.site hg).region _) ?_ ?_ (l.middle hu hc p hp)
    h.smooth f d hf' hd' (fun x hx => (l.site hg).side h.far _ x (subset_closure hx)) ht
  · intro z hz hnorm
    rw [← axes_xy] at hnorm ⊢
    exact l.outside hg _ axes.toHomeomorph rfl hz (hnorm.trans_lt (hd.trans S.high_lt))
  intro z hz
  simp_rw [← axes_xy]
  exact l.cover hg hu axes.toHomeomorph rfl z hz

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.realizes
