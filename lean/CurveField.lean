import CurveChart
import MoveJoint

noncomputable section
namespace Rotating.Energy.Meridian
open Set Filter Topology FPW Circle MeasureTheory TraceReader
open scoped Real
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096
variable {μ τ r L : ℝ} {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {δ : Smooth}
    {u : H Ω} {w : Wave 2} {p : Surface L} {b : TraceReader.Coordinates (2*L)}
    {d : ℝ × Angle → Plane}
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

theorem State.terminal (h : State μ τ r Ω V F δ u w)
    (a : TraceReader.Coordinates.Collar b Ω d)
    (hi : ∀ x ∈ Ioc 0 (2*L), ∀ t : ℝ, F (b.P (x,t)) ∈ V)
    (hd : ∀ x ∈ Ioo 0 (2*L), ∀ t : ℝ, δ (b.P (x,t)) = -1)
    (c : ℂ) (j : ℤ) :
    TraceReader.Coordinates.endRead Ω a.pos b c u j =
      mean j (fun t : ℝ => c * w (F (b.P (2*L,t)))) := by
  let U := fun x t : ℝ => w (F (b.P (x,t)))
  have hc : ContinuousOn (Function.uncurry U) (Ioc 0 (2*L) ×ˢ univ) := by
    intro z hz
    exact (h.smooth _ (hi z.1 hz.1 z.2)).continuousAt.comp_continuousWithinAt
      (f := fun y : ℝ × ℝ => F (b.P (y.1,y.2))) (F.continuous.continuousAt.comp_continuousWithinAt
        (a.cont.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl) z hz))
  have hp (x : ℝ) (_ : x ∈ Ioc 0 (2*L)) : Function.Periodic (U x) (2*π) := by
    intro t
    simp only [U,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hz : ∀ z ∈ band (2*L), F (b.P z) ∈ V ∧ δ (b.P z) = -1 := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    let s := AddCircle.equivIoc (2*π) 0 t
    have ht : (s.val : Angle) = t := AddCircle.coe_equivIoc
    rw [← ht]
    exact ⟨hi x (Ioo_subset_Ioc_self hx) s.val,hd x hx s.val⟩
  apply TraceReader.Coordinates.end_read (U := U) a u hc hp _ c j
  exact TraceReader.Coordinates.field_slices (b := b)
    (Z := {x | F x ∈ V ∧ δ x = -1}) (F := w ∘ F) u hz
    (h.energy.mono (fun _ he hx => he hx.1 hx.2)) (fun _ _ _ => rfl)

theorem State.low (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ)
    (c : ℂ) {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}
    (z : Chart hL hs K) (he : ∀ x ∈ Icc 0 (2*L), ∀ t, z.U x t = c * p.U w x t) :
    TraceReader.Coordinates.lowRead Ω a.collar.pos a.B c (s+1) K u = z.low := by
  have hc := h.cylinder a
  apply TraceReader.Coordinates.low_read (U := p.U w) a.collar u
    (hc.cont.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl))
    (fun x hx => p.period_U w x (Ioc_subset_Icc_self hx)) _ (h.zero a) c z he
  apply TraceReader.Coordinates.field_slices (b := a.B)
    (Z := {x | F x ∈ V ∧ δ x = -1}) (F := w ∘ F) u a.into_band
    (h.energy.mono (fun _ hh hx => hh hx.1 hx.2))
  intro x hx t
  exact congrArg w (a.image x (Ioo_subset_Icc_self hx) t)

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.State.terminal
#print axioms Rotating.Energy.Meridian.State.low
