import InteriorPhysical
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
theorem interior_from_energy (hn : 3 ≤ n+2) (rings : ReturnRings) (c f : ContDiffBump (0:Plane))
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
    ∃ (w : Wave 2) (field pot : Square), ContDiffOn ℝ (↑(⊤:ℕ∞)) w V ∧
      (⇑((u.val + l z : Bundle) none) ∘ F.symm =ᵐ[volume.restrict V] w) ∧
      (⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w) ∧
      (⇑field =ᵐ[volume.restrict V] w) ∧
      (⇑pot =ᵐ[volume.restrict V] force (n+2) R w) ∧
      Tested rings.r c v V field pot := by
  let Y := fun q => embed proj (y q)
  have hR := f.rIn_pos.trans (f.rIn_lt_rOut.trans (ho.trans_lt hr))
  obtain ⟨hl',hv⟩ := lift_graph hF hM hc₁ hcut hl
  have hb : ∀ᵐ x, F x ∈ V → Y z x = F x 1 ∧ β x = 1 := by
    filter_upwards [coord_ae proj (y z),hβ] with x hx hx'
    exact fun h => ⟨hx.trans (hy x h),hx' h⟩
  let raw := ⇑((u.val + l z : Bundle) none) ∘ F.symm
  have hm : AEStronglyMeasurable raw (volume.restrict V) :=
    ((Lp.stronglyMeasurable ((u.val + l z : Bundle) none)).comp_measurable
      F.symm.continuous.measurable).aestronglyMeasurable
  have hw : ∀ᵐ x, F x ∈ V → (u.val + l z : Bundle) none x = raw (F x) :=
    Eventually.of_forall fun x _ => by simp [raw]
  obtain ⟨field,pot,hf,hq⟩ := local_squares hF op.measurableSet hV
    ((u.val + l z : Bundle) none) hm hw (n+2) pos
  have hp (x) (hx : x ∈ V) := pos x (subset_closure hx)
  have ht := test_transport (M := M) (Y := Y) (l := l) u raw hF hiF hΩ op hV hsub hmask
    inner hM hR hz hg hp hb hl' hw field pot hf hq
  have weak := transport_continuous rings c (up f) p' M Y β l z h0 hc u v k hk field pot ht eq
  have hpot : ⇑pot =ᵐ[volume.restrict V] force (n+2) R field := by
    filter_upwards [hf,hq] with x hx hx'
    rw [hx',force,force,hx]
  have he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] field := by
    filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem (compact_annulus a b).measurableSet,
      ae_restrict_of_ae_restrict_of_subset sub hf,
      ae_restrict_of_ae (Lp.coeFn_add (restrictValue Ω u) (l z none))] with x hx hx' hx'' hsum
    have he' : F.symm x = x := F.symm_apply_eq.mpr (outer hx').symm
    have hδ : δ x = 0 := hc₂ hx'
    rw [hx'']
    unfold raw
    rw [Function.comp_apply,he']
    change _ = (restrictValue Ω u + l z none) x
    rw [hsum,Pi.add_apply,hx,liftWave,hδ,mul_zero,add_zero]
  obtain ⟨w,hreg,heq⟩ := smooth_from_return hn rings c f h0 hc hi ho hr ha hac hdb u
    field pot he v hret op sub hp hpot weak
  refine ⟨w,field,pot,hreg,hf.symm.trans heq,he.trans (ae_restrict_of_ae_restrict_of_subset sub heq),
    heq,?_,weak⟩
  filter_upwards [hpot,heq] with x hx hx'
  rw [hx,force,force,hx']

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.interior_from_energy
