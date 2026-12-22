import RimPhysical
noncomputable section
namespace Rotating.Energy.Coordinates
open Meridian Incident Interior
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem state_from_energy (hn : 3 ≤ n+2) (rings : ReturnRings) (c f : ContDiffBump (0:Plane))
    (h0 : rings.r.a = 0) (hc : c.rOut < rings.r.b)
    (hi : f.rIn = rings.r.c) (ho : f.rOut = rings.r.d) (hr : rings.r.d < R)
    (ha : 0 < a) (hac : a < rings.r.c) (hdb : rings.r.d < b)
    (u : H Ω)
    (v : C(rings.r.Inner,ℂ))
    (hret : ∀ z : rings.r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω rings.r) u y ∂area (annulus rings.r.c rings.r.d))
    (V : Set Plane) (op : IsOpen V) (sub : annulus a b ⊆ V)
    (pos : ∀ x ∈ closure V, 0 < R+x 1)
    (M : TurnControl → MatrixField) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl)
    (k p' : Mask) (hk : k.Flat rings.O 0)
    {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (A y : TurnControl → C(W,ℝ)) (δ : Smooth)
    (hc₁ : HasCompactSupport ⇑δ)
    (hc₂ : EqOn (⇑δ) 0 (annulus a b))
    (hl : consistent proj (graph δ) (((↑(n+2:ℕ):ℝ)-2)/2)
      z.2 (M z) (A z) (y z) (l z))
    (F : Plane ≃ₜ Plane) (hF : ContDiff ℝ 1 F) (hiF : ContDiff ℝ 1 F.symm)
    (hΩ : IsOpen Ω) (hV : Bornology.IsBounded V) (hsub : F ⁻¹' V ⊆ Ω)
    (hmask : ∀ x, F x ∈ V → k.a x = 1)
    (inner : EqOn F id (annulus c.rIn c.rOut)) (outer : EqOn F id (annulus a b))
    (hM : Aligned F (M z)) (hz : z.2 = R⁻¹)
    (hg : Regular (M z) (embed proj (y z)) z.2)
    (hcut : ∀ x ∈ tsupport ⇑δ, A z (proj x) = F x 0 ∧ y z (proj x) = F x 1)
    (hy : ∀ x, F x ∈ V → y z (proj x) = F x 1)
    (hβ : ∀ᵐ x, F x ∈ V → β x = 1)
    (eq : turnEquation Ω (n+2) M (fun q => embed proj (y q)) β z u -
      collar Ω rings.next (p'.adj rings.O) ((up f).coef rings.S) u -
      weakSource ((down c).adj _) (inward Ω rings.r) v = turnDatum Ω (n+2) M (fun q => embed proj (y q)) β l z) :
    ∃ w : Wave 2, State (exponent n) R⁻¹ c.rIn Ω V F δ u w ∧
      (⇑((u.val + l z : Bundle) none) ∘ F.symm =ᵐ[volume.restrict V] (w - incoming (exponent n) R⁻¹)) ∧
      (⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] (w - incoming (exponent n) R⁻¹)) ∧
      ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming (exponent n) R⁻¹) V ∧
      ∃ field pot : Square,
        (⇑field =ᵐ[volume.restrict V] (w - incoming (exponent n) R⁻¹)) ∧
        (⇑pot =ᵐ[volume.restrict V] force (n+2) R (w - incoming (exponent n) R⁻¹)) ∧
        Tested rings.r c v V field pot := by
  obtain ⟨w,field,pot,reg,hraw,he,hf,hq,weak⟩ := interior_from_energy hn rings c f h0 hc hi ho
    hr ha hac hdb u v hret V op sub pos M β l z k p' hk proj A y δ hc₁ hc₂ hl F hF hiF hΩ
    hV hsub hmask inner outer hM hz hg hcut hy hβ eq
  have hR := f.rIn_pos.trans (f.rIn_lt_rOut.trans (ho.trans_lt hr))
  obtain ⟨_,hv⟩ := lift_graph hF hM hc₁ hcut hl
  rw [hz,show (((↑(n+2:ℕ):ℝ)-2)/2) = exponent n by unfold exponent; push_cast; ring] at hv
  have st := physical_state hR hiF hsub op pos reg hv hraw h0 hc hf hq weak
  let W := fill V (exponent n) R⁻¹ w
  have hw : w =ᵐ[volume.restrict V] (W - incoming (exponent n) R⁻¹) :=
    ae_restrict_of_forall_mem op.measurableSet fun _ hx => (fill_agrees _ _ _ hx).symm
  refine ⟨W,st,hraw.trans hw,he.trans (ae_restrict_of_ae_restrict_of_subset sub hw),
    reg.congr (fill_agrees _ _ _),field,pot,hf.trans hw,?_,weak⟩
  filter_upwards [hq,hw] with x hx hx'
  rw [hx,force,force,hx']

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.state_from_energy
