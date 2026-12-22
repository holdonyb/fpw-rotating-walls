import ShellSource
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ}

def xy (s y : ℝ) : Plane := s • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1

@[simp] theorem left (s y : ℝ) : xy s y 0 = s := by simp [xy]
@[simp] theorem right (s y : ℝ) : xy s y 1 = y := by simp [xy]
@[simp] theorem both (x : Plane) : xy (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp

def foot (R : ℝ) (z : Point (n+1)) := xy (z 0) (‖transverse z‖-R)
theorem continuous_foot (R : ℝ) : Continuous (foot (n := n) R) := by
  have hc : Continuous (@transverse n) := (transverseL n).continuous
  unfold foot xy
  fun_prop

theorem at_section (R : ℝ) (i : Fin n) (x : Plane) (h : 0 ≤ R+x 1) :
    foot R (sectionPoint i (x 0) (R+x 1)) = x := by
  rw [foot,section_norm _ _ _ h,add_sub_cancel_left]
  simp [sectionPoint]

def lift (R : ℝ) (m : Mask) (s r : ℝ) := m.wave (xy s (r-R))

theorem slice_lift (R : ℝ) (m : Mask) : slice R (lift R m) = m.wave := by
  funext x
  simp [slice,lift]

theorem lift_smooth (R : ℝ) (m : Mask) (j : ℕ) :
    ContDiff ℝ j (Function.uncurry (lift R m)) := by
  have he : ContDiff ℝ j m.wave := Complex.ofRealCLM.contDiff.comp (contDiff_infty.mp m.smooth j)
  exact he.comp (f := fun p : ℝ × ℝ => xy p.1 (p.2-R)) (by unfold xy; fun_prop)

variable (R : ℝ) (f : ContDiffBump (0:Plane))

theorem radius_bound {z : Point (n+1)} (h : ‖foot R z‖ ≤ f.rOut) :
    |‖transverse z‖-R| ≤ f.rOut ∧ |z 0| ≤ f.rOut := by
  constructor
  · simpa [foot] using (PiLp.norm_apply_le (foot R z) 1).trans h
  simpa [foot] using (PiLp.norm_apply_le (foot R z) 0).trans h

theorem support_bound {z : Point (n+1)}
    (h : z ∈ tsupport (revolve (lift R (down f)))) : ‖foot R z‖ ≤ f.rOut := by
  refine closure_minimal (s := Function.support (revolve (n := n) (lift R (down f))))
    (t := {w | ‖foot R w‖ ≤ f.rOut}) ?_
    (isClosed_le (continuous_foot R).norm continuous_const) h
  intro w hw
  by_contra! hh
  have he : f (foot R w) = 0 := f.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_ge hh)
  change (↑(f (foot R w)) : ℂ) ≠ 0 at hw
  exact hw (by rw [he,Complex.ofReal_zero])

theorem away_axis (hr : f.rOut < R) {z : Point (n+1)}
    (h : z ∈ tsupport (revolve (lift R (down f)))) : 0 < ‖transverse z‖ := by
  linarith [(abs_le.mp (radius_bound R f (support_bound R f h)).1).1]

theorem rotated_mask (hr : f.rOut < R) :
    ContDiff ℝ 4 (revolve (n := n) (lift R (down f))) ∧
    HasCompactSupport (revolve (n := n) (lift R (down f))) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport (revolve (lift R (down f)))
    · exact revolve_smooth (away_axis R f hr hz) (lift_smooth R (down f) 4).contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (zero_away hz)
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (2*(R+f.rOut)))
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  obtain ⟨h1,h2⟩ := radius_bound R f (support_bound R f (subset_tsupport _ hz))
  have hp := f.rOut_pos
  have hs : ‖transverse z‖ ≤ R+f.rOut := by linarith [(abs_le.mp h1).2]
  have hq := sq_le_sq.mpr (show |z 0| ≤ |f.rOut| by rwa [abs_of_pos hp])
  nlinarith [transverse_sq z,sq_le_sq₀ (norm_nonneg _) (show 0 ≤ R+f.rOut by linarith) |>.mpr hs]

theorem off_ring {z : Point (n+1)} (h : foot R z ∉ annulus f.rIn f.rOut) :
    ∃ c : ℂ, revolve (lift R (down f)) =ᶠ[𝓝 z] fun _ => c := by
  obtain ⟨c,hc⟩ := down_away f (foot R z) (by simpa [annulus] using h)
  refine ⟨c,?_⟩
  filter_upwards [((continuous_foot R).tendsto z).eventually hc] with y hy
  exact congrArg Complex.ofReal hy

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.rotated_mask
