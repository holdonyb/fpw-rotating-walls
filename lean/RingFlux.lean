import RingCurrent

noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Filter Topology Weak Shell Dilation Mask
open scoped RealInnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

theorem smooth_ring_copy {S : Set Plane} {F : Wave 2} {a d b : ℝ}
    (hF : ∀ j : ℕ, ContDiffOn ℝ j F Sᶜ) (hs : IsClosed S)
    (hb : S ⊆ closedBall 0 d) (hd : 0 < d) (ha : d < a) (hab : a ≤ b) :
    ∃ g : Smooth, ∀ x ∈ annulus a b, ⇑g =ᶠ[𝓝 x] F := by
  let c : ContDiffBump (0:Plane) := ⟨(d+a)/2,(d+3*a)/4,by linarith,by linarith⟩
  let e : ContDiffBump (0:Plane) := ⟨b+1,b+2,by linarith,by linarith⟩
  let G := (e : Plane → ℝ) • ((up c).a • F)
  have hc : ContDiff ℝ (↑(⊤:ℕ∞)) G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ S
    · have hx' := hb hx
      rw [mem_closedBall] at hx'
      have hh : dist x 0 < c.rIn := by change dist x 0 < (d+a)/2; linarith
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [up_inside c hh] with y hy
      simp [G,hy]
    exact e.contDiff.contDiffAt.smul ((up c).smooth.contDiffAt.smul
      ((contDiffOn_infty.mpr hF).contDiffAt (hs.isOpen_compl.mem_nhds hx)))
  have ht : HasCompactSupport G := e.hasCompactSupport.smul_right
  refine ⟨ht.toSchwartzMap hc,?_⟩
  intro x hx
  have hc' : c.rOut < dist x 0 := by
    rw [dist_zero_right]
    have : a ≤ ‖x‖ := hx.1
    change (d+3*a)/4 < ‖x‖
    linarith
  have he : dist x 0 < e.rIn := by
    rw [dist_zero_right]
    have : ‖x‖ ≤ b := hx.2
    change ‖x‖ < b+1
    linarith
  filter_upwards [up_outside c hc',down_inside e he] with y hy hy'
  change (down e).a y • ((up c).a y • F y) = F y
  rw [hy,hy',one_smul,one_smul]

namespace ReturnRings
variable (b : ReturnRings) {Ω : Set Plane} {R : ℝ} {m p : Mask}

theorem weak_flux (h : b.Layout Ω R m p)
    (L : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hL : ∀ u, L u = helm (domain R) u)
    (u : H Ω) (he : helm Ω u = collar Ω b.next (p.adj b.O) (m.coef b.S) u)
    {a d : ℝ} (hd : 0 < b.r.d) (ha : b.r.d < a) (had : a ≤ d)
    (hr : d < R) (hm : m.Flat (annulus a d) 1)
    (hp : EqOn p.a (fun _ => 1) (annulus a d))
    (ψ : Mask) (hψ : ψ.Away (annulus a d)) (hz : ψ.Flat b.O 0) :
    (∫ x, ψ.flow (b.field m u) x) = 0 := by
  have h0 (v : H Ω) : helm Ω u (ψ.cut (V := Ω) inter_subset_left v) = 0 := by
    rw [he,b.same_collar]
    exact ψ.source_zero (V := Ω) inter_subset_left (compact_annulus b.e b.f) hz v
      (p.adj b.O) (b.outgoing Ω m u)
  have hsub : annulus a d ⊆ domain R := by
    intro x hx
    rw [domain,mem_ball,dist_zero_right]
    exact lt_of_le_of_lt hx.2 hr
  have hsep : Disjoint (annulus a d) b.S :=
    disjoint_left.mpr fun _ hx hy => (not_le.mpr ha) (hx.1.trans hy.2)
  have heq := b.exterior_match (compact_annulus a d) hsub hsep hm hp h L hL u
    (fun _ => DFunLike.congr_fun he _)
  have hb : b.S ⊆ closedBall (0:Plane) b.r.d := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact hx.2
  obtain ⟨g,hg⟩ := smooth_ring_copy (b.exterior_solution u m).1
    (compact_annulus _ _).isClosed hb hd ha had
  exact ψ.local_flow (compact_annulus _ _).isClosed hψ u h0 _ heq g hg

end ReturnRings
end Rotating.Energy
#print axioms Rotating.Energy.ReturnRings.weak_flux
