import AxisLap
noncomputable section
namespace Rotating
open Filter Topology
variable {n : ℕ} {z : Point (n+1)} {U : ℝ → ℝ → ℂ}

def transverseL (n : ℕ) : Point (n+1) →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := transverse
    map_add' := fun a b => by ext; simp [transverse]
    map_smul' := fun c a => by ext; simp [transverse] }

theorem revolve_smooth {j : WithTop ℕ∞} (hz : 0 < ‖transverse z‖)
    (hU : ContDiffAt ℝ j (Function.uncurry U) (z 0,‖transverse z‖)) :
    ContDiffAt ℝ j (revolve U) z :=
  hU.comp z (((EuclideanSpace.proj 0 : Point (n+1) →L[ℝ] ℝ).contDiff.contDiffAt).prodMk
    ((transverseL n).contDiff.contDiffAt.norm ℝ (norm_pos_iff.mp hz)))

theorem radial_smooth {j : WithTop ℕ∞}
    (hU : ContDiffAt ℝ j (Function.uncurry U) (z 0,‖transverse z‖)) :
    ContDiffAt ℝ j (U (z 0)) ‖transverse z‖ :=
  hU.comp _ (contDiffAt_const.prodMk contDiffAt_id)

def conjugated (n : ℕ) (U : ℝ → ℝ → ℂ) := fun x => weighted (((n:ℝ)-1)/2) (U x)

theorem local_transport {C Z : ℝ → ℝ → ℂ}
    (hz : 0 < ‖transverse z‖)
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (z 0,‖transverse z‖))
    (hC : ContDiffAt ℝ 2 (Function.uncurry C) (z 0,‖transverse z‖))
    (hZ : ContDiffAt ℝ 2 (Function.uncurry Z) (z 0,‖transverse z‖))
    (he : axisP (n+1) (conjugated n U) (z 0) ‖transverse z‖ =
      axisP (n+1) (C * conjugated n Z) (z 0) ‖transverse z‖ -
        C (z 0) ‖transverse z‖ * axisP (n+1) (conjugated n Z) (z 0) ‖transverse z‖) :
    lap (revolve U) z + revolve U z = -cutSource (revolve C) (revolve Z) z := by
  have hp : ContDiffAt ℝ 2 (Function.uncurry (C*Z)) (z 0,‖transverse z‖) := hC.mul hZ
  have ht (V : ℝ → ℝ → ℂ) (hv : ContDiffAt ℝ 2 (Function.uncurry V) (z 0,‖transverse z‖)) :
      axisP (n+1) (conjugated n V) (z 0) ‖transverse z‖ =
        (↑(‖transverse z‖ ^ (((n:ℝ)-1)/2) : ℝ) : ℂ) * (-lap (revolve V) z - revolve V z) :=
    axis_conjugate hz (revolve_smooth hz hv) (radial_smooth hv)
  have e : C * conjugated n Z = conjugated n (C*Z) := by
    funext a b
    simp [conjugated,weighted,mul_left_comm]
  rw [e,ht _ hU,ht _ hp,ht _ hZ,
    show revolve (C*Z) (n := n) = revolve C * revolve Z by rfl,
    lap_prod_at (revolve_smooth hz hC) (revolve_smooth hz hZ),Pi.mul_apply] at he
  have hne := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz (((n:ℝ)-1)/2)).ne'
  apply mul_left_cancel₀ hne
  change _ = _ - revolve C z * _ at he
  linear_combination -he

end Rotating
#print axioms Rotating.local_transport
