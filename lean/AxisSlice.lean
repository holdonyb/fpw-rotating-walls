import EnergyReturn
import AxisField
import MaskMeasure

noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {R : ℝ} {U B : ℝ → ℝ → ℂ} {x : Plane} {n : ℕ}

def slice (R : ℝ) (U : ℝ → ℝ → ℂ) : Wave 2 := fun x => U (x 0) (R+x 1)

theorem lap_slice (hu : ContDiffAt ℝ 2 (slice R U) x) :
    lap (slice R U) x =
      deriv (deriv (fun t => U t (R+x 1))) (x 0) + deriv (deriv (U (x 0))) (R+x 1) := by
  change (∑ i, partialD i (partialD i (slice R U)) x) = _
  rw [Fin.sum_univ_two,slice_second hu,slice_second hu]
  congr 1
  · let g := fun t => U t (R+x 1)
    have he : (fun t : ℝ => slice R U (x+t • EuclideanSpace.single 0 1)) =
        (fun t => g (x 0+t)) := by
      funext t
      simp [slice,g,PiLp.add_apply,PiLp.smul_apply]
    rw [he,show deriv (fun t => g (x 0+t)) = (fun t => deriv g (x 0+t)) from
      funext (deriv_comp_const_add g _),deriv_comp_const_add,add_zero]
  have he : (fun t : ℝ => slice R U (x+t • EuclideanSpace.single 1 1)) =
      (fun t => U (x 0) ((R+x 1)+t)) := by
    funext t
    simp [slice,PiLp.add_apply,PiLp.smul_apply,add_assoc]
  rw [he,show deriv (fun t => U (x 0) ((R+x 1)+t)) =
    (fun t => deriv (U (x 0)) ((R+x 1)+t)) from
      funext (deriv_comp_const_add _ _),deriv_comp_const_add,add_zero]

theorem slice_comm (N : ℕ) (hb : ContDiffAt ℝ 2 (slice R B) x)
    (hu : ContDiffAt ℝ 2 (slice R U) x) :
    axisP N (B*U) (x 0) (R+x 1) - B (x 0) (R+x 1) * axisP N U (x 0) (R+x 1) =
    cutSource (slice R B) (slice R U) x := by
  have he := lap_prod_at hb hu
  change lap (slice R (B*U)) x = _ at he
  rw [lap_slice (show ContDiffAt ℝ 2 (slice R (B*U)) x from hb.mul hu),lap_slice hu,slice] at he
  simp only [axisP,Pi.mul_apply]
  linear_combination -he

theorem radial_power (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (↑(Real.sqrt r):ℂ)^n = (↑(r ^ (((↑(n+1:ℕ):ℝ)-1)/2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hr.le]
  congr 2
  push_cast
  ring

theorem lifted_comm (hr : 0 < R+x 1)
    (hb : ContDiffAt ℝ 2 (Function.uncurry B) (x 0,R+x 1))
    (hu : ContDiffAt ℝ 2 (Function.uncurry U) (x 0,R+x 1))
    (hc : ContDiffAt ℝ 2 (slice R B) x)
    (hv : ContDiffAt ℝ 2 (slice R (conjugated (n+1) U)) x) :
    profileAt (n := n) (-cutSource (revolve B) (revolve U)) R x =
      -cutSource (slice R B) (slice R (conjugated (n+1) U)) x := by
  let z := sectionPoint (0:Fin (n+1)) (x 0) (R+x 1)
  have h0 : z 0 = x 0 := by simp [z,sectionPoint]
  have h1 : ‖transverse z‖ = R+x 1 := section_norm _ _ _ hr.le
  have hz : 0 < ‖transverse z‖ := h1.symm ▸ hr
  have ht (F : ℝ → ℝ → ℂ) (hf : ContDiffAt ℝ 2 (Function.uncurry F) (x 0,R+x 1)) :
      axisP (n+2) (conjugated (n+1) F) (x 0) (R+x 1) =
      (↑(Real.sqrt (R+x 1)):ℂ)^n * (-lap (revolve F) z - revolve F z) := by
    rw [radial_power n hr,← h0,← h1]
    rw [← h0,← h1] at hf
    exact axis_conjugate hz (revolve_smooth hz hf) (radial_smooth hf)
  have e : B * conjugated (n+1) U = conjugated (n+1) (B*U) := by
    funext a b
    simp [conjugated,weighted,mul_left_comm]
  rw [← slice_comm (n+2) hc hv,e,ht U hu,ht (B*U) (hb.mul hu)]
  have he : B (x 0) (R+x 1) = revolve B z := by rw [revolve,h0,h1]
  rw [← h0,← h1] at hb hu
  rw [he,show revolve (B*U) (n := n+1) = revolve B * revolve U by rfl,
    lap_prod_at (revolve_smooth hz hb) (revolve_smooth hz hu),Pi.mul_apply]
  change _ * (-cutSource (revolve B) (revolve U) z) = _
  ring

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.lifted_comm
