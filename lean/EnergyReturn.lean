import EnergyCritical
import EnergyShift

noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Shell Weak Real
variable {n : ℕ} {R : ℝ}

def profileAt (f : Wave (n+2)) (R : ℝ) (y : Plane) : ℂ :=
  (↑(√(R+y 1)):ℂ)^n * readMeridian 0 f (y 0) (R+y 1)

theorem prof_cont (f : Wave (n+2)) (hc : Continuous f) (R : ℝ) :
    Continuous (profileAt (n := n) f R) := by
  unfold profileAt readMeridian sectionPoint
  apply Continuous.mul
  · fun_prop
  exact hc.comp (f := fun y : Plane => sectionPoint 0 (y 0) (R+y 1)) (by unfold sectionPoint; fun_prop)

theorem wall_distance (w y : Plane) (R : ℝ) :
    wallD (w 0 - y 0) (R+w 1) (R+y 1) = ‖w-y‖ := by
  rw [wallD,← Real.sqrt_sq (norm_nonneg (w-y)),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [PiLp.sub_apply]

theorem on_annulus (hn : 1 ≤ n) (r : Annuli) (hr : r.d < R)
    (f : Wave (n+2)) (hc : Continuous f) (hs : HasCompactSupport f)
    (hi : ∀ y z, SameRing y z → f y = f z)
    (ho : ∀ y : Plane, y ∉ annulus r.c r.d → 0 < R+y 1 → readMeridian 0 f (y 0) (R+y 1) = 0)
    (w : r.Inner) :
    profileAt (freeField f) R w.val = ∫ y : r.Outer, profileAt f R y.val *
      propagation (n+2) R ‖w.val-y.val‖ (w.val 1) (y.val 1) ∂area (annulus r.c r.d) := by
  have hw : 0 < R+w.val 1 := by
    have h : -r.d ≤ w.val 1 := r.bands.left w
    linarith
  have hy (y : Plane) (h : y ∈ annulus r.c r.d) : 0 < R+y 1 := by
    have hh : -r.d ≤ y 1 := r.bands.right ⟨y,h⟩
    linarith
  let G := fun x b => (↑(√b):ℂ)^n * readMeridian 0 f x b *
    propagation (n+2) R (wallD (w.val 0-x) (R+w.val 1) b) ((R+w.val 1)-R) (b-R)
  have eq (y : Plane) : G (y 0) (R+y 1) =
      profileAt f R y * propagation (n+2) R ‖w.val-y‖ (w.val 1) (y 1) := by
    simp only [G,profileAt,wall_distance,add_sub_cancel_left]
  have hz (y : Plane) (h : y ∉ annulus r.c r.d) (h' : 0 < R+y 1) :
      G (y 0) (R+y 1) = 0 := by
    simp only [G,ho y h h',mul_zero,zero_mul]
  have hcon : ContinuousOn (fun y : Plane => G (y 0) (R+y 1)) (annulus r.c r.d) := by
    rw [continuousOn_iff_continuous_restrict]
    let hk := (curved r.bands (by omega : 3 ≤ n+2) R).curry w
    apply Continuous.congr ((prof_cont f hc R).comp continuous_subtype_val |>.mul hk.continuous)
    exact fun y => (eq y.val).symm
  exact (physical_return hn f _ hw hc hs hi R).trans
    ((shift (compact_annulus r.c r.d) hy G hz hcon).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun y => eq y.val)))

theorem measured_return (hn : 1 ≤ n) (r : Annuli) (hr : r.d < R)
    (f : Wave (n+2)) (hc : Continuous f) (hs : HasCompactSupport f)
    (hi : ∀ y z, SameRing y z → f y = f z)
    (ho : ∀ y : Plane, y ∉ annulus r.c r.d → 0 < R+y 1 → readMeridian 0 f (y 0) (R+y 1) = 0)
    {Ω : Set Plane} (χ : Coeff r.Outer) (u : H Ω) (A : ℂ)
    (matchSrc : ∀ᵐ y : r.Outer ∂area (annulus r.c r.d),
        profileAt f R y.val = A * comm χ (outward Ω r) u y)
    (w : r.Inner) :
    profileAt (freeField f) R w.val = A * ∫ y : r.Outer,
      propagation (n+2) R ‖w.val-y.val‖ (w.val 1) (y.val 1) * comm χ (outward Ω r) u y
        ∂area (annulus r.c r.d) := by
  rw [on_annulus hn r hr f hc hs hi ho w, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [matchSrc] with y hy
  rw [hy]
  ring

end Rotating.Energy
#print axioms Rotating.Energy.measured_return
#print axioms Rotating.Energy.on_annulus
