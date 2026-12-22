import ReturnCopy
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem physical_scatter (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
    (h0 : r.a = 0) (hc : c.rOut < r.b)
    (hi : f.rIn = r.c) (ho : f.rOut = r.d) (hr : r.d < R)
    (ha : 0 < a) (hac : a < r.c) (hdb : r.d < b)
    (u : H Ω) (U : ℝ → ℝ → ℂ) (w : Wave 2) (A : ℂ)
    (hs : ∀ x ∈ annulus r.c r.d, ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1))
    (hw : ∀ x ∈ annulus a b, ContDiffAt ℝ (↑(⊤:ℕ∞)) w x)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w)
    (hv : EqOn (slice R (conjugated (n+1) U)) (fun z => A * w z) (annulus a b))
    (v : C(r.Inner,ℂ))
    (hret : ∀ z : r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω r) u y ∂area (annulus r.c r.d))
    (hA : A ≠ 0)
    (D : Set (Point (n+2)))
    (rim : ∀ x ∈ frontier D, ‖foot R x‖ ≤ c.rIn ∧ plane (axialDirection hn) x + revolve U x = 0)
    (bd : ∀ x ∈ Dᶜ, ‖foot R x‖ ≤ r.d → ContinuousWithinAt (revolve U) Dᶜ x)
    (V : Set Plane) (op : IsOpen V)
    (loc : ∀ x ∈ (closure D)ᶜ, ‖foot R x‖ ≤ r.d →
      foot R x ∈ V ∧ ContDiffAt ℝ 2 (Function.uncurry U) (x 0,‖transverse x‖))
    (matchU : EqOn (slice R (conjugated (n+1) U)) (fun z => A * w z) V)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (field pot : Square)
    (valEq : ⇑field =ᵐ[volume.restrict V] w)
    (potEq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R w)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (weak : ∀ φ : Smooth, ∀ hφ : tsupport φ ⊆ V,
      ⟪value (Ptest φ),field⟫ + ⟪pot,value φ⟫ =
      weakSource ((down c).adj _) (inward V r) v (ofSmooth φ hφ)) :
    let C := lift R (down c)
    let B := lift R (down f)
    let Z := actualReturn (0:Fin (n+1)) B U
    LocalProblem hn (0:Fin (n+1)) D C B U ∧
      solves 1 (axialDirection hn) D (revolve B * revolve U - revolve C * revolve Z + revolve Z)
        (sourceFar volume (-cutSource (revolve B) (revolve U)) (greenAmp (n+2))) := by
  intro C B Z
  obtain ⟨_,hv'⟩ := exact_return (by omega : 1 ≤ n) r f hi ho hr ha hac hdb
    u U w A hs hw he hv v hret
  obtain ⟨g,hg⟩ := core_copy (n := n) f U (ho.trans_lt hr) (r.gap.trans_eq hi.symm)
    A⁻¹ (by rwa [hi,ho])
  have hg' (z : r.Inner) : v z = g z.val := by
    rw [hg _ z.property.2,hv',inv_mul_cancel_left₀ hA]
  have h := from_weak hn r c f h0 hc hi ho hr ha hac hdb u U w A hs hw he hv v hret g hg'
    D rim bd V op loc matchU reg field pot valEq potEq pos weak
  have hd : ‖axialDirection hn‖ = 1 := by simp [axialDirection]
  exact ⟨h,(axis_field 0 (by omega) hd h.hα h.hβ h.ha h.hb h.sep h.rim h.hw h.away h.h3 h.data).2.2⟩

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.physical_scatter
