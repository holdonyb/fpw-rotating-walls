import AxisRead
import ScaleWave

noncomputable section
namespace Rotating
open Filter Topology MeasureTheory Set
variable {n : ℕ} {D : Set (Point (n+1))} {C B U : ℝ → ℝ → ℂ}

def actualReturn (i : Fin n) (B U : ℝ → ℝ → ℂ) :=
  readMeridian i (freeField (-cutSource (revolve B) (revolve U)))

/-- A meridian problem using the exact free-space return restricted to a
single half-plane. The source, radiation and the returned C² profile
are constructed. The comparison with the angular integral is separate. -/
theorem axis_field (i : Fin n) (hn : 2 ≤ n+1) {d : Point (n+1)} (hd : ‖d‖ = 1)
    (hα : ContDiff ℝ 2 (revolve (n := n) C)) (hβ : ContDiff ℝ 4 (revolve (n := n) B))
    (ha : HasCompactSupport (revolve (n := n) C)) (hb : HasCompactSupport (revolve (n := n) B))
    (sep : ∀ x : Point (n+1), (revolve B =ᶠ[𝓝 x] fun _ => 1) ∨
      (revolve C =ᶠ[𝓝 x] fun _ => 0))
    (rim : ∀ x ∈ frontier D, revolve C x = 1 ∧ revolve B x = 1 ∧ plane d x + revolve U x = 0)
    (hw : ∀ x ∈ Dᶜ, x ∈ tsupport (revolve B) → ContinuousWithinAt (revolve U) Dᶜ x)
    (away : ∀ x : Point (n+1), x ∈ tsupport (revolve B) → 0 < ‖transverse x‖)
    (h3 : ∀ x : Point (n+1), (∃ c : ℂ, revolve B =ᶠ[𝓝 x] fun _ => c) ∨
        (ContDiffAt ℝ 2 (Function.uncurry B) (x 0,‖transverse x‖) ∧
         ContDiffAt ℝ 3 (Function.uncurry U) (x 0,‖transverse x‖)))
    (data : ∀ x ∈ (closure D)ᶜ, x ∈ tsupport (revolve B) →
      let p := (x 0,‖transverse x‖)
      let Z := actualReturn i B U
      ContDiffAt ℝ 2 (Function.uncurry U) p ∧
      ContDiffAt ℝ 2 (Function.uncurry C) p ∧
      axisP (n+1) (conjugated n U) p.1 p.2 =
        axisP (n+1) (C * conjugated n Z) p.1 p.2 -
          C p.1 p.2 * axisP (n+1) (conjugated n Z) p.1 p.2) :
    let Z := actualReturn i B U
    ContDiff ℝ 2 (Function.uncurry Z) ∧
    freeField (-cutSource (revolve (n := n) B) (revolve U)) = revolve Z ∧
    solves 1 d D (revolve B * revolve U - revolve C * revolve Z + revolve Z)
      (sourceFar volume (-cutSource (revolve B) (revolve U)) (greenAmp (n+1))) := by
  intro Z
  let f := -cutSource (revolve (n := n) B) (revolve U)
  have hs (x : Point (n+1)) : (∃ c : ℂ, revolve B =ᶠ[𝓝 x] fun _ => c) ∨
      (0 < ‖transverse x‖ ∧ ContDiffAt ℝ 2 (Function.uncurry B) (x 0,‖transverse x‖) ∧
         ContDiffAt ℝ 3 (Function.uncurry U) (x 0,‖transverse x‖)) := by
    by_cases ht : x ∈ tsupport (revolve B)
    · exact (h3 x).imp_right (fun h => ⟨away x ht,h⟩)
    · exact Or.inl ⟨0,zero_away ht⟩
  have he : freeField f = revolve Z := by
    apply kernel_repr i
    intro x y hxy
    exact congrArg Neg.neg (source_on_ring hxy ((hs x).imp_right fun h =>
      ⟨h.1,h.2.1,h.2.2.of_le (by norm_num)⟩))
  have hz : ContDiff ℝ 2 (Function.uncurry Z) := by
    obtain ⟨h1,h2⟩ := regular_source (v := revolve U) hβ hb fun x =>
      (hs x).imp_right fun h => revolve_smooth h.1 h.2.2
    exact read_smooth i (true_free_inverse hn h1 h2).1
  refine ⟨hz,he,meridian_splice hn hd hα hβ ha hb sep rim hw away
    (fun x => (h3 x).imp_right And.right) he ?_⟩
  intro x hx ht
  obtain ⟨a,b,c⟩ := data x hx ht
  exact ⟨a,b,hz.contDiffAt,c⟩

end Rotating
#print axioms Rotating.axis_field
