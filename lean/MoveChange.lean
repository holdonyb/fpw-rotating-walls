import MoveSolve
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

structure Change (A : ℝ) (Ω V : Set Plane) where
  F : Plane ≃ₜ Plane
  proper : ProperMove F
  fixed : ∀ x, A ≤ ‖x‖ → F x = x
  open_ref : IsOpen Ω
  open_new : IsOpen V
  bounded_ref : Bornology.IsBounded Ω
  bounded_new : Bornology.IsBounded V
  pre : F ⁻¹' V ⊆ Ω
  post : F.symm ⁻¹' Ω ⊆ V

namespace Change
variable {A : ℝ} {Ω V : Set Plane} (b : Change A Ω V)
def take := b.proper.transport b.open_ref b.bounded_new b.pre
def give := b.proper.inv.transport b.open_new b.bounded_ref b.post

theorem onto : Function.Surjective b.take :=
  b.proper.onto b.open_ref b.bounded_new b.pre b.open_new b.bounded_ref b.post

theorem take_ae (v : H V) :
    ⇑(restrictValue Ω (b.take v)) =ᵐ[volume] (⇑(restrictValue V v) ∘ b.F) :=
  b.proper.transport_value _ _ _ _

theorem give_ae (u : H Ω) :
    ⇑(restrictValue V (b.give u)) =ᵐ[volume] (⇑(restrictValue Ω u) ∘ b.F.symm) :=
  b.proper.inv.transport_value _ _ _ _

theorem represent (u : H Ω) :
    ⇑(restrictValue Ω u) =ᵐ[volume] (⇑(restrictValue V (b.give u)) ∘ b.F) := by
  filter_upwards [pull_ae b.proper.back (b.give_ae u)] with x hx
  simp only [Function.comp_apply,b.F.symm_apply_apply] at hx ⊢
  exact hx.symm

theorem same (d : Change A Ω V) (t : H V) : Same A (b.take t) (d.take t) := by
  filter_upwards [b.take_ae t,d.take_ae t] with x hx hy hh
  rw [hx,hy,Function.comp_apply,Function.comp_apply,b.fixed x hh.le,d.fixed x hh.le]

theorem copied (d : Change A Ω V) (u : H Ω) : Same A u (d.take (b.give u)) := by
  filter_upwards [b.represent u,d.take_ae (b.give u)] with x hx hy hh
  rw [hx,hy,Function.comp_apply,Function.comp_apply,b.fixed x hh.le,d.fixed x hh.le]

theorem compare {d : Change A Ω V} {u v : H Ω} (h : d.take (b.give u) = v) :
    ∀ᵐ x, restrictValue Ω u (b.F.symm x) = restrictValue Ω v (d.F.symm x) := by
  subst v
  filter_upwards [b.give_ae u,pull_ae d.proper.forward (F := d.F.symm)
    (d.take_ae (b.give u))] with x he hf
  simp only [Function.comp_apply,d.F.apply_symm_apply] at he hf
  exact he.symm.trans hf.symm

theorem energy_eq {D : MatrixField} {y β : Coef} {τ : ℝ} {Y : Plane → ℝ}
    (ha : Aligned b.F D) (hg : Regular D y τ)
    (hy : ∀ᵐ x, y x = Y (b.F x) ∧ β x = 1)
    (γ : ℝ) (u : H univ) (w : Wave 2)
    (hu : ⇑(restrictValue univ u) =ᵐ[volume] (w ∘ b.F))
    (φ : Smooth) (hφ : tsupport ⇑φ ⊆ V) :
    form (space Ω).subtypeL (principalPart D) (volumePart D γ τ y β) u.val
      (b.take (ofSmooth φ hφ)) = ProperMove.response γ τ Y w φ :=
  b.proper.pull_test b.open_ref b.bounded_new b.pre ha hg hy γ u w hu φ hφ

end Change
end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.Change.energy_eq
#print axioms Rotating.Energy.Coordinates.Change.compare
