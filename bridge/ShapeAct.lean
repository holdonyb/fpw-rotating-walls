import ShapeBody
import SmallDevice

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
open Energy Energy.PlaneTransfer
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 4096

abbrev Params := (Space × ℝ) × Plane
def center (g : Space) : Params := ((g,0),0)
def adjust (q : Params) : Knob :=
  let r := wallPhase (-q.1.2)
  (r - 1,((r.re • q.1.1,r.im • q.1.1),q.2))

theorem adjust_zero : adjust (center 0) = 0 := by
  simp [adjust,center,wallPhase]

theorem adjust_analytic (z : Params) : AnalyticAt ℝ adjust z := by
  have ha : AnalyticAt ℝ (fun q : Params => q.1.1) z :=
    ((ContinuousLinearMap.fst ℝ Space ℝ).comp
      (ContinuousLinearMap.fst ℝ (Space × ℝ) Plane)).analyticAt z
  have ht : AnalyticAt ℝ (fun q : Params => q.1.2) z :=
    ((ContinuousLinearMap.snd ℝ Space ℝ).comp
      (ContinuousLinearMap.fst ℝ (Space × ℝ) Plane)).analyticAt z
  have hh : AnalyticAt ℝ (fun q : Params => q.2) z :=
    (ContinuousLinearMap.snd ℝ (Space × ℝ) Plane).analyticAt z
  let f := fun q : Params => wallPhase (-q.1.2)
  have hr : AnalyticAt ℝ f z := (wallPhase_analyticAt _).comp ht.neg
  have he : AnalyticAt ℝ (fun q => (f q).re) z := (Complex.reCLM.analyticAt _).comp hr
  have hi : AnalyticAt ℝ (fun q => (f q).im) z := (Complex.imCLM.analyticAt _).comp hr
  exact (hr.sub analyticAt_const).prod (((he.smul ha).prod (hi.smul ha)).prod hh)

def act (q : Params) (x : Plane) := x + mapField x (adjust q)
theorem act_fixed (q : Params) {x : Plane} (h : A ≤ ‖x‖) : act q x = x := by
  simp [act,map_fixed h]

theorem act_eq (g : Space) (t : ℝ) (h : Plane) (z : ℂ) :
    act ((g,t),h) (E z) =
    E (z + z * ((gate z : ℂ) * (wallPhase (-t) - 1) + wallPhase (-t) * response z g)) +
      liftCut z • h := by
  rw [act,mapField,E.symm_apply_apply,ContinuousLinearMap.comp_apply]
  change E z + E (z * (gate z • (wallPhase (-t) - 1) +
    (response z ((wallPhase (-t)).re • g) +
      Complex.I * response z ((wallPhase (-t)).im • g))) + liftCut z • E.symm h) = _
  rw [map_smul,map_smul,Complex.real_smul,Complex.real_smul,Complex.real_smul,
    map_add E,map_smul,E.apply_symm_apply,← add_assoc,← map_add]
  have hp : ((wallPhase (-t)).re : ℂ) + ((wallPhase (-t)).im : ℂ)*Complex.I =
      wallPhase (-t) := Complex.re_add_im _
  congr 3
  linear_combination z * response z g * hp

theorem act_at (g : Space) (t : ℝ) (h : Plane) {x : ℝ} (hx : x ∈ Icc 0 T) (θ : ℝ) :
    act ((g,t),h) (E (roundPoint x θ)) =
      E (wallPhase (-t) * point g x θ) + liftCut (roundPoint x θ) • h := by
  rw [act_eq,gate_eq (round_mem hx θ),← shift_point hx,Complex.ofReal_one]
  congr 2
  ring

theorem act_plain (g : Space) {x : ℝ} (hx : x ∈ Icc 0 T) (θ : ℝ) :
    act (center g) (E (roundPoint x θ)) = E (point g x θ) := by
  rw [center,act_at _ _ _ hx]
  simp [wallPhase]

theorem act_spin (g : Space) (t : ℝ) {x : ℝ} (hx : x ∈ Icc 0 T) (θ : ℝ) :
    act ((rotate t g,t),0) (E (roundPoint x θ)) = E (point g x (θ-t)) := by
  rw [act_at _ _ _ hx,smul_zero,add_zero]
  change E (_ * P a (coeff L s (rotate t g)) (coord x θ)) =
    E (P a (coeff L s g) (coord x (θ-t)))
  rw [P_slice _ _ (show 4 ≤ s by decide) hx,P_slice _ _ (show 4 ≤ s by decide) hx]
  have hw := CenterRotation.wall_rotate (a * Real.exp x) (L := L) hx
    (show 3 ≤ s by decide) t (θ-t) g
  rw [sub_add_cancel] at hw
  rw [hw,← mul_assoc,← CenterRotation.phase_add,add_neg_cancel]
  simp [wallPhase]

end Rotating.Shape
#print axioms Rotating.Shape.adjust_analytic
#print axioms Rotating.Shape.act_spin
