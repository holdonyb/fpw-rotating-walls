import InteriorEquation
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
noncomputable section
namespace Rotating.Energy.Interior
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid Meridian
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V K Ω : Set Plane} {n : ℕ}

theorem smooth_dense (r : Annuli) (h0 : r.a = 0) (p : C(r.Inner,ℂ) → Prop)
    (hp : IsClosed {v | p v})
    (h : ∀ (v : C(r.Inner,ℂ)) (g : Smooth), (∀ z : r.Inner, v z = g z.val) → p v)
    (v : C(r.Inner,ℂ)) : p v := by
  obtain ⟨w,rfl⟩ := v.exists_restrict_eq (compact_annulus _ _).isClosed
  let res : C(Plane,ℂ) → C(r.Inner,ℂ) := fun f => f.restrict (annulus r.a r.b)
  have hr : Continuous res := by
    let i : C(r.Inner,Plane) := ⟨Subtype.val,continuous_subtype_val⟩
    exact ContinuousMap.continuous_precomp i
  have hb : 0 ≤ r.b := h0.symm.trans_le r.first
  let c : ContDiffBump (0:Plane) := ⟨r.b+1,r.b+2,by linarith,by linarith⟩
  have hw := ContinuousMap.dense_setOf_contDiff (E := Plane) (F := ℂ) w
  refine closure_minimal ?_ (hp.preimage hr) hw
  intro f hf
  have hg : ContDiff ℝ (↑(⊤:ℕ∞)) (⇑c • ⇑f) := c.contDiff.smul hf
  have hs : HasCompactSupport (⇑c • ⇑f) := c.hasCompactSupport.smul_right
  apply h (res f) (hs.toSchwartzMap hg)
  intro z
  change f z.val = c z.val • f z.val
  rw [c.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact le_trans z.property.2 (by dsimp [c]; linarith)),one_smul]

theorem match_continuous (r : Annuli) (c : ContDiffBump (0:Plane)) (h0 : r.a = 0)
    (hc : c.rOut < r.b) (v : C(r.Inner,ℂ)) (t : H Ω) (s : H V)
    (he : ⇑(restrictValue Ω t) =ᵐ[volume.restrict (annulus c.rIn c.rOut)] ⇑(restrictValue V s)) :
    weakSource ((down c).adj _) (inward Ω r) v t =
      weakSource ((down c).adj _) (inward V r) v s := by
  refine smooth_dense r h0 (fun w => weakSource ((down c).adj _) (inward Ω r) w t =
    weakSource ((down c).adj _) (inward V r) w s) ?_
    (fun w g hg => match_inner r c h0 hc w g hg t s he) v
  exact isClosed_eq ((weakSource ((down c).adj _) (inward Ω r)).flip t).continuous
    ((weakSource ((down c).adj _) (inward V r)).flip s).continuous

variable (b : ReturnRings) (c : ContDiffBump (0:Plane)) (m p : Mask)
    (D : TurnControl → MatrixField) (Y : TurnControl → Coef) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl)

theorem transport_continuous (h0 : b.r.a = 0) (hc : c.rOut < b.r.b)
    (u : H Ω) (v : C(b.r.Inner,ℂ))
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
  have hm := match_continuous b.r c h0 hc v t (ofSmooth φ hφ)
    (hi.trans (ae_restrict_of_ae (value_ae φ).symm))
  rw [← hf,map_add,add_apply,← hm]
  let L := form (space Ω).subtypeL (principalPart (D z))
    (volumePart (D z) (strength n) z.2 (Y z) β)
  change L u.val t - weakSource ((down c).adj _) (inward Ω b.r) v t = -L (l z) t at heq
  change L u.val t + L (l z) t = _
  rw [sub_eq_iff_eq_add.mp heq]
  abel

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.transport_continuous
