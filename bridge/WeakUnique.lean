import OuterZero
import WeakContinue
noncomputable section
namespace Rotating.Energy.ReturnRings
open MeasureTheory Set Metric Filter Topology Weak Shell Dilation Mask
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable (b : ReturnRings) {Ω : Set Plane} {R : ℝ} {m p : Mask}

structure Setup (Ω : Set Plane) (R : ℝ) (m p : Mask) : Prop extends b.Layout Ω R m p where
  pos : 0 < b.r.d
  radius : b.e < R
  on_gap : ∀ x : Plane, b.r.d < ‖x‖ → m.a =ᶠ[𝓝 x] fun _ => 1
  inside_gap : ∀ x : Plane, ‖x‖ < b.e → p.a x = 1

theorem unique (ho : IsOpen Ω) (hc : IsPreconnected Ω) (h : b.Setup Ω R m p)
    (L : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hL : ∀ u, L u = helm (domain R) u)
    (u : H Ω) (he : helm Ω u = collar Ω b.next (p.adj b.O) (m.coef b.S) u) : u = 0 := by
  obtain ⟨a,ha,ha'⟩ := exists_between b.gap
  obtain ⟨d,had,hd⟩ := exists_between ha'
  have hm : m.Flat (annulus a d) 1 := fun x hx => h.on_gap x (ha.trans_le hx.1)
  have hp : EqOn p.a (fun _ => 1) (annulus a d) :=
    fun x hx => h.inside_gap x (lt_of_le_of_lt hx.2 hd)
  obtain ⟨hu,hz⟩ := b.shell_zero h.toLayout L hL u he h.pos ha had hd (hd.trans h.radius) hm hp
  refine Regular.weak_continue ho hc u hu (compact_annulus _ _).measurableSet hz ?_
  obtain ⟨s,hs,hs'⟩ := exists_between had
  let x : Plane := PlaneTransfer.E (s : ℂ)
  have hx : ‖x‖ = s := by
    rw [show x = PlaneTransfer.E (s : ℂ) by rfl,PlaneTransfer.norm_E,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ((h.pos.trans ha).trans hs)]
  refine ⟨x,h.outer ⟨?_,?_⟩,?_⟩
  · rw [domain,mem_ball,dist_zero_right,hx]
    exact hs'.trans (hd.trans h.radius)
  · apply subset_tsupport
    have hv := (h.on_gap x (by rw [hx]; exact ha.trans hs)).eq_of_nhds
    exact ne_of_eq_of_ne hv one_ne_zero
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show a < ‖x‖ by rwa [hx]) (show ‖x‖ < d by rwa [hx]))] with y hy
    exact ⟨le_of_lt hy.1,le_of_lt hy.2⟩

theorem setup_disk {A : ℝ} (ha : 0 < A) (K : Set Plane) (hk : K ⊆ closedBall 0 A)
    (hr : A+6 < R) :
    (around A ha).Setup (domain R \ K) R (up (second A ha)) (down (lastCut A ha)) := by
  refine ⟨fixed_layout A ha K hk hr,?_,?_,?_,?_⟩
  · change 0 < A+4
    linarith
  · change A+5 < R
    linarith
  · exact fun x hx => up_outside _ (by rwa [dist_zero_right])
  exact fun x hx => down_inside _ (by rwa [dist_zero_right]) |>.eq_of_nhds

end Rotating.Energy.ReturnRings
#print axioms Rotating.Energy.ReturnRings.unique
#print axioms Rotating.Energy.ReturnRings.setup_disk
