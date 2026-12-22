import FlatTransport
noncomputable section
namespace Rotating.Energy.Coordinates
open Meridian Incident Interior
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω V : Set Plane}

theorem flat_local (rings : ReturnRings) (c : ContDiffBump (0:Plane)) (h0 : rings.r.a = 0)
    (hc : c.rOut < rings.r.b) (op : IsOpen V) (pos : ∀ x ∈ V, 0 < R+x 1)
    (field : Square) (h : Tested rings.r c 0 V field 0) :
    ∃ w : Wave 2, ContDiffOn ℝ (↑(⊤:ℕ∞)) w V ∧ ⇑field =ᵐ[volume.restrict V] w ∧
      ∀ x ∈ V, lap w x + w x = 0 := by
  have hzero (w : Wave 2) : ⇑(0:Square) =ᵐ[volume.restrict V] force 4 R w := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure Plane))] with x hx
    rw [hx,force]
    norm_num
  obtain ⟨w,hw,he⟩ := across rings.r c h0 hc 0 field 0 h op pos (hzero field) 0 (fun _ => rfl)
  refine ⟨w,hw,he,?_⟩
  have h1 : (down c).Away (annulus rings.r.a rings.r.b) := by
    intro y hy
    refine ⟨0,down_outside c ?_⟩
    rw [dist_zero_right]
    apply hc.trans
    exact lt_of_not_ge (fun h' => hy ⟨h0.trans_le (norm_nonneg y),h'⟩)
  intro x hx
  have heq := local_equation op hx (down c) (compact_annulus _ _) h1 0 (0 : C(rings.r.Inner,ℂ))
    (fun _ => rfl) field 0 w _ hw (force_cont 4 hw.continuousOn pos) he (hzero w) h
  have hg : ⇑(0:Smooth) = (fun _ => (0:ℂ)) := rfl
  rw [hg] at heq
  norm_num [force,cutSource,partialD] at heq
  linear_combination -heq

theorem flat_from_energy (rings : ReturnRings) (c : ContDiffBump (0:Plane))
    (h0 : rings.r.a = 0) (hc : c.rOut < rings.r.b) (u : H Ω)
    (V : Set Plane) (op : IsOpen V) (sub : annulus a b ⊆ V)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (M : TurnControl → MatrixField) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl)
    (k m p' : Mask) (hk : k.Flat rings.O 0)
    {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (A y : TurnControl → C(W,ℝ)) (δ : Smooth)
    (hc₁ : HasCompactSupport ⇑δ)
    (hc₂ : EqOn (⇑δ) 0 (annulus a b))
    (hl : consistent proj (graph δ) (((n:ℝ)-2)/2)
      z.2 (M z) (A z) (y z) (l z))
    (F : Plane ≃ₜ Plane) (hF : ContDiff ℝ 1 F) (hiF : ContDiff ℝ 1 F.symm)
    (hΩ : IsOpen Ω) (hV : Bornology.IsBounded V) (hsub : F ⁻¹' V ⊆ Ω)
    (hmask : ∀ x, F x ∈ V → k.a x = 1)
    (inner : EqOn F id (annulus c.rIn c.rOut)) (outer : EqOn F id (annulus a b))
    (hM : Aligned F (M z)) (hz : z.2 = 0)
    (hg : Regular (M z) (embed proj (y z)) z.2)
    (hcut : ∀ x ∈ tsupport ⇑δ, A z (proj x) = F x 0 ∧ y z (proj x) = F x 1)
    (eq : (turnEquation Ω n M (fun q => embed proj (y q)) β z -
      collar Ω rings.next (p'.adj rings.O) (m.coef rings.S)) u =
        turnDatum Ω n M (fun q => embed proj (y q)) β l z) :
    ∃ w : Wave 2, State (((n:ℝ)-2)/2) 0 c.rIn Ω V F δ u w ∧
      (⇑((u.val + l z : Bundle) none) ∘ F.symm =ᵐ[volume.restrict V] (w - incoming (((n:ℝ)-2)/2) 0)) ∧
      (⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] (w - incoming (((n:ℝ)-2)/2) 0)) ∧
      ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming (((n:ℝ)-2)/2) 0) V ∧
      ∀ x ∈ V, lap (w - incoming (((n:ℝ)-2)/2) 0) x + (w - incoming (((n:ℝ)-2)/2) 0) x = 0 := by
  let Y := fun q => embed proj (y q)
  obtain ⟨hl',hv⟩ := lift_graph hF hM hc₁ hcut hl
  let raw := ⇑((u.val + l z : Bundle) none) ∘ F.symm
  have hm : AEStronglyMeasurable raw (volume.restrict V) :=
    ((Lp.stronglyMeasurable ((u.val + l z : Bundle) none)).comp_measurable
      F.symm.continuous.measurable).aestronglyMeasurable
  have hw : ∀ᵐ x, F x ∈ V → (u.val + l z : Bundle) none x = raw (F x) :=
    Eventually.of_forall fun x _ => by simp [raw]
  obtain ⟨field,hf⟩ := square_of_local op.measurableSet
    (push_local hF op.measurableSet hV ((u.val + l z : Bundle) none) hm hw)
  have ht := flat_transport (β := β) (M := M) (Y := Y) (l := l) (n := n)
    u raw hF hiF hΩ op hV hsub hmask inner hM hz hg hl' hw field hf
  have weak := transport_continuous rings c m p' M Y β l z h0 hc u 0 k hk field 0 ht
    (by rw [map_zero,sub_zero]; exact eq)
  obtain ⟨w,reg,heq,helm⟩ := flat_local rings c h0 hc op pos field weak
  have raw_eq := hf.symm.trans heq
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
  rw [hz] at hv
  let μ := (((n:ℝ)-2)/2)
  have st : State μ 0 c.rIn Ω V F δ u (fill V μ 0 w) := by
    apply state_of_raw hiF hsub op (by simp) reg hv raw_eq
    intro x hx _
    simpa [zeroth] using helm x hx
  have hval : w =ᵐ[volume.restrict V] (fill V μ 0 w - incoming μ 0) :=
    ae_restrict_of_forall_mem op.measurableSet fun _ hx => (fill_agrees _ _ _ hx).symm
  refine ⟨_,st,raw_eq.trans hval,he.trans (ae_restrict_of_ae_restrict_of_subset sub
    (heq.trans hval)),reg.congr (fill_agrees _ _ _),?_⟩
  intro x hx
  have hnear : fill V μ 0 w - incoming μ 0 =ᶠ[𝓝 x] w :=
    Filter.eventually_of_mem (op.mem_nhds hx) fun _ h => fill_agrees _ _ _ h
  rw [nearby_lap hnear,hnear.eq_of_nhds]
  exact helm x hx

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.flat_from_energy
