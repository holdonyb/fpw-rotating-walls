import InteriorAnnulus
noncomputable section
namespace Rotating.Energy.Interior
open Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem smooth_from_return (hn : 3 ≤ n+2) (rings : ReturnRings) (c f : ContDiffBump (0:Plane))
    (h0 : rings.r.a = 0) (hc : c.rOut < rings.r.b)
    (hi : f.rIn = rings.r.c) (ho : f.rOut = rings.r.d) (hr : rings.r.d < R)
    (ha : 0 < a) (hac : a < rings.r.c) (hdb : rings.r.d < b)
    (u : H Ω) (field pot : Square)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] field)
    (v : C(rings.r.Inner,ℂ))
    (hret : ∀ z : rings.r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω rings.r) u y ∂area (annulus rings.r.c rings.r.d))
    {V : Set Plane} (op : IsOpen V) (sub : annulus a b ⊆ V)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (hq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R field)
    (h : Tested rings.r c v V field pot) :
    ∃ w : Wave 2, ContDiffOn ℝ (↑(⊤:ℕ∞)) w V ∧ ⇑field =ᵐ[volume.restrict V] w := by
  obtain ⟨w,reg,hw⟩ := away rings.r c h0 hc v field pot h op pos hq
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hac rings.r.gap)
  have hat := (le_max_left _ _).trans_lt ht
  have hbt := (le_max_right _ _).trans_lt ht
  have hos : IsOpen (V ∩ {x | rings.r.b < ‖x‖}) :=
    op.inter (isOpen_lt continuous_const continuous_norm)
  have sm : annulus t b ⊆ annulus a b :=
    fun _ hx => ⟨hat.le.trans hx.1,hx.2⟩
  have sub' : annulus t b ⊆ V ∩ {x | rings.r.b < ‖x‖} :=
    fun _ hx => ⟨sub (sm hx),hbt.trans_le hx.1⟩
  have hw' : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus t b)] w :=
    EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset sm he)
      (ae_restrict_of_ae_restrict_of_subset sub' hw)
  let U := undo n R w
  have hr' := f.rIn_lt_rOut.trans (ho.trans_lt hr)
  have hR := f.rIn_pos.trans hr'
  have hreg (y : Plane) (hy : y ∈ V ∩ {x | rings.r.b < ‖x‖}) := reg.contDiffAt (hos.mem_nhds hy)
  have hsm (x : Plane) (hx : x ∈ annulus rings.r.c rings.r.d) :
      ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1) := by
    have hv := sub' (show x ∈ annulus t b from
      ⟨ht'.le.trans hx.1,le_trans hx.2 hdb.le⟩)
    exact (undo_smooth n x (pos _ hv.1) (hreg _ hv)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞) ≤ ⊤))
  have hm : EqOn (slice R (conjugated (n+1) U)) (fun z => amplitude n R * w z) V :=
    fun y hy => undo_slice n w (pos y hy)
  obtain ⟨_,heq⟩ := exact_return (by omega : 1 ≤ n) rings.r f hi ho hr (ha.trans hat) ht' hdb
    u U w (amplitude n R) hsm (fun x hx => hreg x (sub' hx)) hw' (hm.mono (sm.trans sub)) v hret
  obtain ⟨G,hG⟩ := core_copy (n := n) f U (ho.trans_lt hr) (rings.r.gap.trans_eq hi.symm)
    (amplitude n R)⁻¹ (by rwa [hi,ho])
  have hG' (y : rings.r.Inner) : v y = G y.val := by
    rw [hG _ y.property.2,heq,inv_mul_cancel_left₀ (amp_ne n hR)]
  exact across rings.r c h0 hc v field pot h op pos hq G hG'

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.smooth_from_return
