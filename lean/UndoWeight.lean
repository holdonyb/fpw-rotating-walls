import PhysicalScatter
import PhysicalPair
noncomputable section
namespace Rotating.Energy.Meridian
open Set Filter Topology Shell Metric Mask Solid
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {R : ℝ} {n : ℕ} {w : Wave 2}

def exponent (n : ℕ) := (((↑(n+1:ℕ):ℝ)-1)/2)
def amplitude (n : ℕ) (R : ℝ) : ℂ := ↑(R ^ exponent n : ℝ)
def undo (n : ℕ) (R : ℝ) (w : Wave 2) (s r : ℝ) : ℂ :=
  amplitude n R / amplitude n r * w (xy s (r-R))

theorem amp_ne (n : ℕ) (hR : 0 < R) : amplitude n R ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hR _).ne'

theorem undo_slice (n : ℕ) (w : Wave 2) {x : Plane} (hx : 0 < R+x 1) :
    slice R (conjugated (n+1) (undo n R w)) x = amplitude n R * w x := by
  change amplitude n (R+x 1) * (amplitude n R / amplitude n (R+x 1) *
    w (xy (x 0) (R+x 1-R))) = _
  rw [add_sub_cancel_left,both,← mul_assoc,mul_div_cancel₀ _ (amp_ne n hx)]

theorem undo_total (n : ℕ) (w : Wave 2) (hR : 0 < R) (s t : ℝ) (hp : 0 < R+t) :
    Complex.exp (Complex.I * (s:ℂ)) + undo n R w s (R+t) =
      amplitude n R / amplitude n (R+t) *
        (Incident.incidentValue (exponent n) R⁻¹ s t + w (xy s t)) := by
  have he : (↑((1+R⁻¹*t)^exponent n:ℝ):ℂ) = amplitude n (R+t) / amplitude n R := by
    rw [show 1+R⁻¹*t = (R+t)/R by field_simp,Real.div_rpow hp.le hR.le,Complex.ofReal_div]
    rfl
  rw [undo,add_sub_cancel_left,Incident.incidentValue,he,mul_add,← mul_assoc,
    div_mul_div_cancel₀ (amp_ne n hp),div_self (amp_ne n hR),one_mul]

theorem undo_smooth (n : ℕ) (x : Plane) (hx : 0 < R+x 1)
    (hw : ContDiffAt ℝ (↑(⊤:ℕ∞)) w x) :
    ContDiffAt ℝ (↑(⊤:ℕ∞)) (Function.uncurry (undo n R w)) (x 0,R+x 1) := by
  let p := (x 0,R+x 1)
  let e := fun z : ℝ × ℝ => xy z.1 (z.2-R)
  have he : e p = x := by simp [p,e]
  have hc : ContDiffAt ℝ (↑(⊤:ℕ∞)) e p := by unfold e xy; fun_prop
  have hw' : ContDiffAt ℝ (↑(⊤:ℕ∞)) (w ∘ e) p := (he.symm ▸ hw : ContDiffAt ℝ _ w (e p)).comp p hc
  have ht : ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun z : ℝ × ℝ => amplitude n z.2) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_snd.rpow_const_of_ne (p := exponent n) hx.ne')
  exact (contDiffAt_const.mul (ht.inv (amp_ne n hx))).mul hw'

theorem undo_cont {D : Set (Point (n+2))} {x : Point (n+2)} (hp : 0 < ‖transverse x‖)
    (h : ContinuousWithinAt (w ∘ foot R) Dᶜ x) :
    ContinuousWithinAt (revolve (undo n R w)) Dᶜ x := by
  have hc : ContinuousAt (fun y : Point (n+2) => amplitude n ‖transverse y‖) x :=
    Complex.ofRealCLM.continuous.continuousAt.comp
      ((Real.contDiffAt_rpow_const_of_ne (p := exponent n) (n := 1) hp.ne').continuousAt.comp
        (f := fun y : Point (n+2) => ‖transverse y‖) (transverseL (n+1)).continuous.norm.continuousAt)
  exact (continuousAt_const.div hc (amp_ne n hp)).continuousWithinAt.mul h

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.undo_total
#print axioms Rotating.Energy.Meridian.undo_smooth
