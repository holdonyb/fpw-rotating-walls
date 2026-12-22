import TestTransport
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem chart_of_energy (hn : 3 ≤ n+2) (rings : ReturnRings) (c f : ContDiffBump (0:Plane))
    (h0 : rings.r.a = 0) (hc : c.rOut < rings.r.b)
    (hi : f.rIn = rings.r.c) (ho : f.rOut = rings.r.d) (hr : rings.r.d < R)
    (ha : 0 < a) (hac : a < rings.r.c) (hdb : rings.r.d < b)
    (u : H Ω) (w : Wave 2)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w)
    (v : C(rings.r.Inner,ℂ))
    (hret : ∀ z : rings.r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω rings.r) u y ∂area (annulus rings.r.c rings.r.d))
    {s K : ℕ} {L : ℝ} {hL : 0 < L} {hs : 1 ≤ s} (g : Space) (p : Circle.Chart hL hs K)
    (D E : Set (ℝ × ℝ)) (V : Set Plane)
    (profiles : Walls L (s+1) g → Profiles D ∧ Profiles E)
    (above : Above R E) (ne : D.Nonempty) (le : D ⊂ E) (cl : closure D ⊂ closure E)
    (od : IsOpen D) (op : IsOpen V)
    (sub : annulus a b ⊆ V)
    (loc : ∀ z : ℝ × ℝ, z ∉ closure D → ‖xy z.1 z.2‖ ≤ rings.r.d → xy z.1 z.2 ∈ V)
    (bd : ∀ z : ℝ × ℝ, z ∈ Dᶜ → ‖xy z.1 z.2‖ ≤ rings.r.d →
      ContinuousWithinAt (fun q : ℝ × ℝ => w (xy q.1 q.2)) Dᶜ z)
    (rim : ∀ z ∈ frontier D, ‖xy z.1 z.2‖ ≤ c.rIn ∧
      Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 + w (xy z.1 z.2) = 0)
    (mid : ∀ z ∈ frontier E, z ∈ frontier D ∨ ‖xy z.1 z.2‖ ≤ c.rIn ∧
      ∃ (t : ℝ) (l : ℂ), Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 + w (xy z.1 z.2) = l * p.U L t)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (field pot : Square)
    (valEq : ⇑field =ᵐ[volume.restrict V] w)
    (potEq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R w)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (M : TurnControl → MatrixField) (Y : TurnControl → Coef) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl)
    (k p' : Mask) (hk : k.Flat rings.O 0)
    (ht : Transport c k M Y β l z (n+2) u V field pot)
    (eq : turnEquation Ω (n+2) M Y β z u -
      collar Ω rings.next (p'.adj rings.O) ((up f).coef rings.S) u -
      weakSource ((down c).adj _) (inward Ω rings.r) v = turnDatum Ω (n+2) M Y β l z) :
    Realizes hn R g p := by
  let U := undo n R w
  have hr' := f.rIn_lt_rOut.trans (ho.trans_lt hr)
  have hR := f.rIn_pos.trans hr'
  have hreg (y : Plane) (hy : y ∈ V) := reg.contDiffAt (op.mem_nhds hy)
  have hsm (x : Plane) (hx : x ∈ annulus rings.r.c rings.r.d) :
      ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1) := by
    have hv := sub (show x ∈ annulus a b from
      ⟨hac.le.trans hx.1,le_trans hx.2 hdb.le⟩)
    exact (undo_smooth n x (pos _ hv) (hreg _ hv)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞) ≤ ⊤))
  have hm : EqOn (slice R (conjugated (n+1) U)) (fun z => amplitude n R * w z) V :=
    fun y hy => undo_slice n w (pos y hy)
  obtain ⟨_,h⟩ := exact_return (by omega : 1 ≤ n) rings.r f hi ho hr ha hac hdb
    u U w (amplitude n R) hsm (fun x hx => hreg x (sub hx)) he (hm.mono sub) v hret
  obtain ⟨G,hG⟩ := core_copy (n := n) f U (ho.trans_lt hr) (rings.r.gap.trans_eq hi.symm)
    (amplitude n R)⁻¹ (by rwa [hi,ho])
  have hG' (y : rings.r.Inner) : v y = G y.val := by
    rw [hG _ y.property.2,h,inv_mul_cancel_left₀ (amp_ne n hR)]
  have weak := transport rings c (up f) p' M Y β l z h0 hc u v G hG' k hk field pot ht eq
  exact chart_realization hn rings.r c f h0 hc hi ho hr ha hac hdb u w he v hret g p
    D E V profiles above ne le cl od op sub loc bd rim mid reg field pot valEq potEq pos weak

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.chart_of_energy
