import FiberBounds
noncomputable section
namespace Rotating
open MeasureTheory Real Set
variable {n : ℕ} {a : ℝ}

/-- Exact volume formula. The potentially singular axial slice is null.
No estimates on spatial derivatives of the angular kernel are required. -/
theorem exact_volume_return (hn : 1 ≤ n) (v : ℝ → ℝ → ℂ) (x : ℝ) (ha : 0 < a)
    (hc : Continuous (revolve (n := n+1) v)) (hs : HasCompactSupport (revolve (n := n+1) v)) :
    (↑(√a):ℂ)^n * readMeridian 0 (freeField (revolve (n := n+1) v)) x a =
    ∫ s, ∫ b in Ioi (0:ℝ), (↑(√b):ℂ)^n * v s b *
      meridianIntegral angularArea (sampled green) (n+2) (fun _ => 1)
        (wallD (x-s) a b) (2*√(a*b)) := by
  apply volume_return hn v x ha hc hs
  · filter_upwards [(volume : Measure ℝ).ae_ne x] with s h
    exact (integrable_slices hn hc hs ha h.symm).1
  · filter_upwards [(volume : Measure ℝ).ae_ne x] with s h
    exact (integrable_slices hn hc hs ha h.symm).2

theorem physical_return (hn : 1 ≤ n) (f : Wave (n+2)) (x : ℝ) (ha : 0 < a)
    (hc : Continuous f) (hs : HasCompactSupport f)
    (hi : ∀ y z, SameRing y z → f y = f z) (R : ℝ) :
    (↑(√a):ℂ)^n * readMeridian 0 (freeField f) x a =
    ∫ s, ∫ b in Ioi (0:ℝ), (↑(√b):ℂ)^n * readMeridian 0 f s b *
      propagation (n+2) R (wallD (x-s) a b) (a-R) (b-R) := by
  have he : f = revolve (readMeridian 0 f) :=
    funext fun y => hi _ _ (section_same 0 y)
  have hv := exact_volume_return hn (readMeridian 0 f) x ha (he ▸ hc) (he ▸ hs)
  rw [← he] at hv
  simpa only [propagation,add_sub_cancel] using hv

end Rotating
#print axioms Rotating.physical_return
