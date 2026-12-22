import MoveEnergy
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

namespace ProperMove
variable {F : Plane ≃ₜ Plane} (h : ProperMove F) {Ω V : Set Plane}
    {D : MatrixField} {y β : Coef} {τ : ℝ} {Y : Plane → ℝ}

/-- The scalar coefficient in physical coordinates, clipped only outside the device. -/
def massFactor (γ τ : ℝ) (Y : Plane → ℝ) (x : Plane) :=
  γ*τ*τ*((1:ℝ)*(1+τ*Y x)⁻¹*(1+τ*Y x)⁻¹)-1

def response (γ τ : ℝ) (Y : Plane → ℝ) (w : Wave 2) (φ : Smooth) :=
  (∫ x, ⟪w x,(Ptest φ + φ : Smooth) x⟫) +
    ∫ x, ⟪massFactor γ τ Y x • w x,φ x⟫

include h in
theorem identical (ha : Aligned F D) (hg : Regular D y τ)
    (hb : ∀ᵐ x, y x = Y (F x) ∧ β x = 1)
    (γ : ℝ) (u : H univ) (w : Wave 2)
    (hu : ⇑(restrictValue univ u) =ᵐ[volume] (w ∘ F))
    (φ : Smooth) (hs : HasCompactSupport ⇑φ) (t : H Ω)
    (ht : ⇑(restrictValue Ω t) =ᵐ[volume] (⇑φ ∘ F))
    (hd : ∀ i, ⇑(derivative Ω i t) =ᵐ[volume] partialD i (⇑φ ∘ F)) :
    form (space Ω).subtypeL (principalPart D) (volumePart D γ τ y β) u.val t =
    response γ τ Y w φ := by
  rw [form_apply,response]
  change energy D u t + ⟪volumePart D γ τ y β (restrictValue univ u),restrictValue Ω t⟫ = _
  congr 1
  · rw [closed_energy h.forward h.back ha hg.det hg.unit u φ hs t hd,
      change h.forward (fun x => ⟪w x,(Ptest φ + φ : Smooth) x⟫)]
    apply integral_congr_ae
    filter_upwards [hu] with x he
    rw [he,Function.comp_apply,real_inner_smul_right]
  rw [change h.forward (fun x => ⟪massFactor γ τ Y x • w x,φ x⟫),
    (mass_action D γ τ y β hg.side hg.inverse).pair]
  apply integral_congr_ae
  filter_upwards [abs_det ha hg.det,hu,ht,hb] with x hx hx' ht' hb'
  rw [ht',Function.comp_apply,hx',Function.comp_apply,massAt,hx,hb'.1,hb'.2,
    mul_smul,real_inner_smul_left]
  rfl

theorem pull_test (ho : IsOpen Ω) (hb : Bornology.IsBounded V)
    (hs : F ⁻¹' V ⊆ Ω) (ha : Aligned F D) (hg : Regular D y τ)
    (hy : ∀ᵐ x, y x = Y (F x) ∧ β x = 1)
    (γ : ℝ) (u : H univ) (w : Wave 2)
    (hu : ⇑(restrictValue univ u) =ᵐ[volume] (w ∘ F))
    (φ : Smooth) (hφ : tsupport ⇑φ ⊆ V) :
    form (space Ω).subtypeL (principalPart D) (volumePart D γ τ y β) u.val
      (h.transport ho hb hs (ofSmooth φ hφ)) = response γ τ Y w φ := by
  have hc : HasCompactSupport ⇑φ :=
    hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hφ.trans subset_closure)
  exact h.identical ha hg hy γ u w hu φ hc _ (h.smooth_value φ) (h.smooth_grad φ)

end ProperMove
end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.ProperMove.pull_test
