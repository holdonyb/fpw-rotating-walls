import PhysicalLimit
import FeedbackArray
import AxisSource

noncomputable section
namespace Rotating
open Filter Topology Set MeasureTheory
variable {n : ℕ}

/-- Physical output of the two meridian equations after identifying the
second component with the actual high-dimensional free convolution.
No global Helmholtz balance or radiation property is supplied. -/
theorem meridian_splice (hn : 2 ≤ n+1) {d : Point (n+1)} (hd : ‖d‖ = 1)
    {D : Set (Point (n+1))} {C U Z : ℝ → ℝ → ℂ} {β : Wave (n+1)}
    (hα : ContDiff ℝ 2 (revolve (n := n) C)) (hβ : ContDiff ℝ 4 β)
    (ha : HasCompactSupport (revolve (n := n) C)) (hb : HasCompactSupport β)
    (sep : ∀ x, (β =ᶠ[𝓝 x] fun _ => 1) ∨ (revolve C =ᶠ[𝓝 x] fun _ => 0))
    (rim : ∀ x ∈ frontier D, revolve C x = 1 ∧ β x = 1 ∧ plane d x + revolve U x = 0)
    (hw : ∀ x ∈ Dᶜ, x ∈ tsupport β → ContinuousWithinAt (revolve U) Dᶜ x)
    (away : ∀ x ∈ tsupport β, 0 < ‖transverse x‖)
    (h3 : ∀ x, (∃ c : ℂ, β =ᶠ[𝓝 x] fun _ => c) ∨
        ContDiffAt ℝ 3 (Function.uncurry U) (x 0,‖transverse x‖))
    (kernel : freeField (-cutSource β (revolve U)) = revolve Z)
    (data : ∀ x ∈ (closure D)ᶜ, x ∈ tsupport β →
      let p := (x 0,‖transverse x‖)
      ContDiffAt ℝ 2 (Function.uncurry U) p ∧
      ContDiffAt ℝ 2 (Function.uncurry C) p ∧
      ContDiffAt ℝ 2 (Function.uncurry Z) p ∧
      axisP (n+1) (conjugated n U) p.1 p.2 =
        axisP (n+1) (C * conjugated n Z) p.1 p.2 -
          C p.1 p.2 * axisP (n+1) (conjugated n Z) p.1 p.2) :
    solves 1 d D (β * revolve U - revolve C * revolve Z + revolve Z)
      (sourceFar volume (-cutSource β (revolve U)) (greenAmp (n+1))) := by
  have h2 (x) (hx : x ∈ (closure D)ᶜ) (ht : x ∈ tsupport β) :
      ContDiffAt ℝ 2 (revolve U) x := revolve_smooth (away x ht) (data x hx ht).1
  have hs (x) : (∃ c : ℂ, β =ᶠ[𝓝 x] fun _ => c) ∨ ContDiffAt ℝ 3 (revolve U) x := by
    by_cases ht : x ∈ tsupport β
    · exact (h3 x).imp_right (revolve_smooth (away x ht))
    · exact Or.inl ⟨0,zero_away ht⟩
  have eq (x) (hx : x ∈ (closure D)ᶜ) (ht : x ∈ tsupport β) :
      lap (revolve U) x + revolve U x = -cutSource (revolve C)
        (freeField (-cutSource β (revolve U))) x := by
    rw [kernel]
    obtain ⟨a,b,c,h⟩ := data x hx ht
    exact local_transport (away x ht) a b c h
  simpa only [kernel] using two_cutoffs hn hd hα hβ ha hb sep rim hw h2 hs eq

end Rotating
#print axioms Rotating.meridian_splice
