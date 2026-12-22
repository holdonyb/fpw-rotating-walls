import AxisSymmetry

noncomputable section
namespace Rotating
open Filter Topology MeasureTheory
variable {n : ℕ} {x y : Point (n+1)} {U B : ℝ → ℝ → ℂ}

def sectionPoint (i : Fin n) (s r : ℝ) : Point (n+1) :=
  s • EuclideanSpace.single 0 1 + r • EuclideanSpace.single i.succ 1

def readMeridian (i : Fin n) (g : Wave (n+1)) (s r : ℝ) := g (sectionPoint i s r)

theorem read_smooth {g : Wave (n+1)} (i : Fin n) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (Function.uncurry (readMeridian i g)) := by
  apply hg.comp (f := fun p : ℝ × ℝ => sectionPoint i p.1 p.2)
  unfold sectionPoint
  fun_prop

theorem section_same (i : Fin n) (x : Point (n+1)) :
    SameRing x (sectionPoint i (x 0) ‖transverse x‖) := by
  have ht (s r : ℝ) : transverse (sectionPoint i s r) = r • EuclideanSpace.single i 1 := by
    ext j
    simp [transverse,sectionPoint]
  refine ⟨by simp [sectionPoint],?_⟩
  rw [ht,norm_smul]
  simp

theorem kernel_repr {f : Wave (n+1)} (i : Fin n)
    (hf : ∀ a b, SameRing a b → f a = f b) :
    freeField f = revolve (readMeridian i (freeField f)) :=
  funext fun a => free_invariant hf (section_same i a)

theorem lap_on_ring (h : SameRing x y) (hx : 0 < ‖transverse x‖)
    (hu : ContDiffAt ℝ 2 (Function.uncurry U) (x 0,‖transverse x‖)) :
    lap (revolve U) x = lap (revolve U) y := by
  have hy : 0 < ‖transverse y‖ := by rwa [← h.2]
  have hv : ContDiffAt ℝ 2 (Function.uncurry U) (y 0,‖transverse y‖) := by
    rwa [← h.1,← h.2]
  rw [axis_lap hx (revolve_smooth hx hu) (radial_smooth hu),
    axis_lap hy (revolve_smooth hy hv) (radial_smooth hv),h.1,h.2]

theorem source_on_ring (h : SameRing x y)
    (hβ : (∃ c : ℂ, revolve B =ᶠ[𝓝 x] fun _ => c) ∨
      (0 < ‖transverse x‖ ∧ ContDiffAt ℝ 2 (Function.uncurry B) (x 0,‖transverse x‖) ∧
       ContDiffAt ℝ 2 (Function.uncurry U) (x 0,‖transverse x‖))) :
    cutSource (revolve B) (revolve U) x = cutSource (revolve B) (revolve U) y := by
  rcases hβ with ⟨c,hc⟩ | ⟨hx,hb,hu⟩
  · obtain ⟨e,he,hz⟩ := ring_isometry (x := y) (y := x) ⟨h.1.symm,h.2.symm⟩
    have ht : Tendsto e (𝓝 y) (𝓝 x) := by simpa only [he] using e.continuous.tendsto y
    have hc' : revolve B =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [ht.eventually hc] with a ha
      change revolve B (e a) = c at ha
      unfold revolve at ha ⊢
      rw [(hz a).1,(hz a).2,ha]
    rw [local_constant_source hc,local_constant_source hc']
  have h1 := lap_on_ring h hx hu
  have hu' : ContDiffAt ℝ 2 (Function.uncurry U) (y 0,‖transverse y‖) := by rwa [← h.1,← h.2]
  have hb' : ContDiffAt ℝ 2 (Function.uncurry B) (y 0,‖transverse y‖) := by rwa [← h.1,← h.2]
  have hy : 0 < ‖transverse y‖ := by rwa [← h.2]
  have hp : ContDiffAt ℝ 2 (Function.uncurry (B*U)) (x 0,‖transverse x‖) := hb.mul hu
  have h2 := lap_on_ring h hx hp
  change lap (revolve B * revolve U) x = lap (revolve B * revolve U) y at h2
  have h3 : revolve B x = revolve B y := by rw [revolve,revolve,h.1,h.2]
  rw [lap_prod_at (revolve_smooth hx hb) (revolve_smooth hx hu),
    lap_prod_at (revolve_smooth hy hb') (revolve_smooth hy hu'),h1,h3] at h2
  exact sub_right_inj.mp h2

end Rotating
#print axioms Rotating.source_on_ring
#print axioms Rotating.kernel_repr
