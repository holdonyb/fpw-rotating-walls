import EnergyCurrent
import ChartRealization
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V K Ω : Set Plane} {n : ℕ}

theorem vanish_outer (b : ReturnRings) (p m : Mask)
    (u t : H Ω) (k : Mask) (hk : k.Flat b.O 0)
    (ht : ∀ᵐ x, k.a x ≠ 1 → restrictValue Ω t x = 0) :
    collar Ω b.next (p.adj b.O) (m.coef b.S) u t = 0 := by
  have he : k.cut (V := Ω) inter_subset_left t = t := by
    apply value_injective
    rw [cut_val]
    apply Lp.ext
    filter_upwards [k.mul_val (restrictValue Ω t),ht] with x h1 h2
    by_cases h : k.a x = 1
    · rw [h1,h,one_smul]
    rw [h1,h2 h,smul_zero]
  rw [b.same_collar,← he]
  exact k.source_zero (V := Ω) inter_subset_left (compact_annulus _ _) hk t _ _

theorem match_inner (r : Annuli) (c : ContDiffBump (0:Plane)) (h0 : r.a = 0)
    (hc : c.rOut < r.b) (v : C(r.Inner,ℂ)) (g : Smooth) (hg : ∀ z : r.Inner, v z = g z.val)
    (t : H Ω) (s : H V)
    (he : ⇑(restrictValue Ω t) =ᵐ[volume.restrict (annulus c.rIn c.rOut)] ⇑(restrictValue V s)) :
    weakSource ((down c).adj _) (inward Ω r) v t =
      weakSource ((down c).adj _) (inward V r) v s := by
  have h1 : (down c).Away (annulus c.rIn c.rOut) := by
    simpa only [dist_zero_right,annulus] using down_away c
  have h2 : (down c).Away (annulus r.a r.b) := by
    intro x hx
    apply h1
    intro h
    exact hx ⟨h0.trans_le (norm_nonneg _),le_trans h.2 hc.le⟩
  have hz := (down c).local_pair (compact_annulus _ _).isClosed h1 t s he
    (ofSmooth g (subset_univ _))
  have h3 := (down c).adjoint_load (compact_annulus _ _) h2 (subset_univ _) g v hg
  exact (h3 (full t)).symm.trans (hz.trans (h3 (full s)))

variable (b : ReturnRings) (c : ContDiffBump (0:Plane)) (m p : Mask)
    (D : TurnControl → MatrixField) (Y : TurnControl → Coef) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl)

def Transport (N : ℕ) (u : H Ω) (V : Set Plane) (field pot : Square) : Prop :=
  ∀ φ : Smooth, ∀ _hφ : tsupport φ ⊆ V, ∃ t : H Ω,
    (∀ᵐ x, p.a x ≠ 1 → restrictValue Ω t x = 0) ∧
    (⇑(restrictValue Ω t) =ᵐ[volume.restrict (annulus c.rIn c.rOut)] ⇑φ) ∧
    form (space Ω).subtypeL (principalPart (D z))
      (volumePart (D z) (strength N) z.2 (Y z) β) (u.val + l z) t =
      ⟪value (Ptest φ),field⟫ + ⟪pot,value φ⟫

theorem transport (h0 : b.r.a = 0) (hc : c.rOut < b.r.b)
    (u : H Ω) (v : C(b.r.Inner,ℂ)) (g : Smooth) (hg : ∀ y : b.r.Inner, v y = g y.val)
    (k : Mask) (hk : k.Flat b.O 0) (field pot : Square)
    (ht : Transport c k D Y β l z n u V field pot)
    (he : turnEquation Ω n D Y β z u - collar Ω b.next (p.adj b.O) (m.coef b.S) u -
      weakSource ((down c).adj _) (inward Ω b.r) v = turnDatum Ω n D Y β l z) :
    ∀ φ : Smooth, ∀ hφ : tsupport φ ⊆ V, ⟪value (Ptest φ),field⟫ + ⟪pot,value φ⟫ =
      weakSource ((down c).adj _) (inward V b.r) v (ofSmooth φ hφ) := by
  intro φ hφ
  obtain ⟨t,hk',hi,hf⟩ := ht φ hφ
  have heq := DFunLike.congr_fun he t
  rw [sub_apply,sub_apply,
    vanish_outer b p m u t k hk hk',sub_zero] at heq
  have hm := match_inner b.r c h0 hc v g hg t (ofSmooth φ hφ)
    (hi.trans (ae_restrict_of_ae (value_ae φ).symm))
  rw [← hf,map_add,add_apply,← hm]
  let L := form (space Ω).subtypeL (principalPart (D z))
    (volumePart (D z) (strength n) z.2 (Y z) β)
  change L u.val t - weakSource ((down c).adj _) (inward Ω b.r) v t = -L (l z) t at heq
  change L u.val t + L (l z) t = _
  rw [sub_eq_iff_eq_add.mp heq]
  abel

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.transport
