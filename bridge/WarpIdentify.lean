import WarpRealizes
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout)

variable {g u : Space} {n : ℕ} {w : Wave 2} {D : Set ℂ} {s₀ far : Field}

theorem connected (q : Params) : IsConnected (closure (l.body q a))ᶜ := by
  rw [body_eq]
  exact Solid.exterior_disks (Solid.dim (by decide : 2 ≤ 2)) _
    (fun i => ⟨_,l.normal_eq q ha i⟩) (l.disk_sep q ha (hab.le.trans hbA))

theorem flat_body (he : l.body (center u) a = E '' D) :
    D = E.toHomeomorph ⁻¹' l.body (center u) a := by
  rw [he]
  exact (preimage_image_eq _ E.injective).symm

theorem identify (hg : Good g) (hu : Valid (center u))
    {v : H (l.site hg).Ω} (h : (l.site hg).Flat n (center u) v w)
    (he : l.body (center u) a = E '' D) (sol : Solution 1 1 D s₀ far) :
    ∀ z ∈ Dᶜ, ‖z‖ < l.stage.high → w (E z) = FPW.total 1 1 s₀ z := by
  have hD := l.flat_body he
  have hd : FPW.exterior D = E.toHomeomorph ⁻¹' (closure (l.body (center u) a))ᶜ := by
    rw [FPW.exterior,hD,← E.toHomeomorph.preimage_closure,preimage_compl]
  have ho : IsOpen D := hD.symm ▸ (l.body_open _ _).preimage E.continuous
  have hc : IsPreconnected (FPW.exterior D) := by
    rw [hd]; exact (E.toHomeomorph.isConnected_preimage.mpr (l.connected _)).isPreconnected
  have ha' : l.stage.B < l.stage.overlap := by unfold Stage.overlap;linarith
  apply PlaneTransfer.identify l.stage.rings l.stage.m h.state ho hc (l.stage.pos.trans ha')
    l.stage.middle l.stage.gap _ _ _ h.smooth h.eq h.ring h.gap sol
  · intro z hz
    rw [hd]
    intro h'
    have ht : ‖E z‖ ≤ l.stage.B := mem_closedBall_zero_iff.mp
      (l.body_bound _ ha (hab.le.trans hbA) h')
    rw [norm_E] at ht
    exact ht.not_gt (ha'.trans_le hz)
  · intro z hz hb
    apply l.outside hg _ E.toHomeomorph hD hz
    change ‖E z‖ < _
    rw [norm_E];exact hb.trans l.stage.high_lt
  exact fun z hz => (l.cover hg hu E.toHomeomorph hD z hz).2

theorem flat_values (hg : Good g) (hu : Valid (center u))
    {v : H (l.site hg).Ω} (h : (l.site hg).Flat n (center u) v w)
    {φ : ℂ ≃ₜ ℂ} (hφ : Marked u φ)
    (sol : Solution 1 1 (shapeDomain φ a ∪ microArray l.M l.N) s₀ far) :
    ∀ x ∈ Icc 0 T, ∀ θ, w ((mainSurface u 0).P x θ) = FPW.total 1 1 s₀ (point u x θ) := by
  have he := l.body_marked hu hφ
  intro x hx θ
  have hk : place (center u) (l.ray none x θ) = E (point u x θ) := by
    rw [ray_central,place_eq,hu.spec.1,act_plain _ hx]
  have hi : 2*l.gap none = T := rfl
  have hm := l.ray_size (center u) none (x := x) (hi ▸ hx.2) θ
  rw [hk,norm_E] at hm
  rw [main_zero]
  apply l.identify hg hu h he sol
  · rw [l.flat_body he,mem_compl_iff,mem_preimage]
    change E (point u x θ) ∉ _
    rw [← hk,body]
    intro h'
    obtain ⟨y,hy,hy'⟩ := h'
    have ht := (place _).injective hy'
    subst y
    rcases hx.1.eq_or_lt with h0|h0
    · subst x
      rcases hy with hz|hz
      · rw [mem_ball_zero_iff,ray_central,norm_round,Real.exp_zero,mul_one] at hz
        exact hz.false
      have hbig := l.far_micro (subset_closure hz)
      rw [ray_central,norm_round,Real.exp_zero,mul_one] at hbig
      exact (hab.trans_le hbA).not_ge hbig
    exact l.ray_clear none ⟨h0,hx.2⟩ θ (subset_closure hy)
  exact hm.trans_lt (by unfold Stage.high;linarith)

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.flat_values
