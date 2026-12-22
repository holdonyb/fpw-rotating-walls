import WarpSurface
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 72000
set_option synthInstance.maxSize 4096

open TraceReader.LogMap

def ringSurface (J : ℝ) (c : ℂ) (r : ℝ) : Surface J :=
  warp r (u := 0) (by simp [shapeData]) c 1

theorem ring_point (J : ℝ) (c : ℂ) (r x t : ℝ) :
    (ringSurface J c r).P x t = E (spir c r (x,t)) := by
  rw [spir_real]
  change E (c + 1 * P r 0 (WarpCylinder.coord x t)) = E (c + (r:ℂ)*Complex.exp
    (WarpCylinder.coord x t))
  simp [P,jet,mode]

theorem norm_spir (c : ℂ) {r : ℝ} (hr : 0 < r) (x t : ℝ) :
    ‖spir c r (x,t) - c‖ = r * Real.exp x := by
  rw [spir_real,ringMap,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,Complex.norm_exp]
  exact congrArg (r * Real.exp ·) (coord_re x t)

theorem central_spir (x t : ℝ) : spir 0 a (x,t) = roundPoint x t := by
  rw [spir_real,ringMap,zero_add];rfl

def mainSurface (g : Space) (t : ℝ) : Surface L :=
  warp a (coeff_shapeData hL.le s g) 0 (wallPhase (-t))

theorem main_point (g : Space) (t x θ : ℝ) :
    (mainSurface g t).P x θ = E (wallPhase (-t)*point g x θ) := by
  change E (0 + wallPhase (-t)*point g x θ) = _
  rw [zero_add]

theorem main_zero (g : Space) (x θ : ℝ) :
    (mainSurface g 0).P x θ = E (point g x θ) := by
  rw [main_point]
  simp [wallPhase]

variable {g : Space} {t : ℝ} {x : ℝ} {h : Plane}

theorem home_main (hq : Valid ((g,t),0)) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    home ((g,t),0) (E (roundPoint x θ)) = (mainSurface g t).P x θ := by
  rw [hq.spec.1,act_at _ _ _ hx,smul_zero,add_zero,main_point]

theorem home_end (hq : Valid ((g,t),h)) (θ : ℝ) :
    home ((g,t),h) (E (roundPoint T θ)) = (mainSurface g t).P T θ + h := by
  rw [hq.spec.1,act_at _ _ _ (right_mem_Icc.mpr hT.le),liftCut_end (norm_round T θ),
    one_smul,main_point]

theorem home_shift (hq : Valid ((rotate t g,t),0)) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    (mainSurface (rotate t g) t).P x θ = (mainSurface g 0).P x (θ-t) := by
  rw [← home_main hq hx,hq.spec.1,act_spin _ _ hx,main_zero]

end Rotating.Shape
#print axioms Rotating.Shape.ring_point
#print axioms Rotating.Shape.home_shift
#print axioms Rotating.Shape.home_end
