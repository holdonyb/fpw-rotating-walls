import PlaneTransfer
noncomputable section
namespace Rotating.Energy.ReturnRings
open MeasureTheory Set Metric Filter Topology Weak Shell Dilation Mask
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable (b : ReturnRings) {Ω : Set Plane} {R : ℝ} {m p : Mask}

theorem shell_zero (h : b.Layout Ω R m p)
    (L : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hL : ∀ u, L u = helm (domain R) u)
    (u : H Ω) (he : helm Ω u = collar Ω b.next (p.adj b.O) (m.coef b.S) u)
    {a d : ℝ} (hd : 0 < b.r.d) (ha : b.r.d < a) (had : a < d)
    (ho : d < b.e) (hr : d < R) (hm : m.Flat (annulus a d) 1)
    (hp : EqOn p.a (fun _ => 1) (annulus a d)) :
    helm Ω u = 0 ∧ ∀ᵐ x ∂volume.restrict (annulus a d), restrictValue Ω u x = 0 := by
  have hf := b.weak_flux h L hL u he hd ha had.le hr hm hp
    _ (ProfileCut.away (hd.trans ha) had)
    (fun _ hx => ProfileCut.large had (ho.trans_le hx.1))
  obtain ⟨hc,hl,hout⟩ := b.exterior_solution u m
  have hs : {x : Plane | b.r.d < ‖x‖} ⊆ b.Sᶜ :=
    fun _ hx hy => not_lt.mpr hy.2 hx
  have hz := PlaneTransfer.from_flux (f := b.field m u) hd.le ha had
    (by simpa using (hc 2).mono hs) (fun x hx => hl x (hs hx)) hout hf
  have hz' : b.outgoing Ω m u = 0 := by
    apply ContinuousMap.ext
    intro x
    exact hz x.val (b.gap.trans_le x.property.1)
  constructor
  · rw [he,b.same_collar,extension,ContinuousLinearMap.comp_apply]
    let T := weakSource (p.adj b.O) (tests Ω (compact_annulus b.e b.f))
    exact (congrArg T hz').trans (map_zero T)
  have hsub : annulus a d ⊆ domain R := by
    intro x hx
    rw [domain,mem_ball,dist_zero_right]
    exact lt_of_le_of_lt hx.2 hr
  have hsep : Disjoint (annulus a d) b.S :=
    disjoint_left.mpr fun _ hx hy => (not_le.mpr ha) (hx.1.trans hy.2)
  filter_upwards [b.exterior_match (compact_annulus a d) hsub hsep hm hp h L hL u
    (fun _ => DFunLike.congr_fun he _),ae_restrict_mem (compact_annulus a d).measurableSet]
    with x hx ht
  exact hx.trans (hz x (ha.trans_le ht.1))

end Rotating.Energy.ReturnRings
#print axioms Rotating.Energy.ReturnRings.shell_zero
