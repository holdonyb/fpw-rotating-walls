import NormLap

noncomputable section
namespace Rotating
open Filter Topology
variable {n : ℕ} {z : Point (n+1)} {U : ℝ → ℝ → ℂ}

theorem axis_lap (hz : 0 < ‖transverse z‖)
    (hu : ContDiffAt ℝ 2 (revolve U) z) (hf : ContDiffAt ℝ 2 (U (z 0)) ‖transverse z‖) :
    lap (revolve U) z =
      deriv (deriv (fun t => U t ‖transverse z‖)) (z 0) +
      (deriv (deriv (U (z 0))) ‖transverse z‖ +
        (((n:ℂ)-1)/‖transverse z‖) * deriv (U (z 0)) ‖transverse z‖) := by
  let v := fun y : Point n => U (z 0) ‖y‖
  have hv : ContDiffAt ℝ 2 v (transverse z) :=
    hf.comp _ (contDiffAt_id.norm ℝ (norm_pos_iff.mp hz))
  rw [← norm_lap hz hf]
  change ∑ i, partialD i (partialD i (revolve U)) z = _ + ∑ i, partialD i (partialD i v) (transverse z)
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [slice_second hu]
    let g := fun t => U t ‖transverse z‖
    have e : (fun t : ℝ => revolve U (z+t • EuclideanSpace.single 0 1)) =
        (fun t => g (z 0+t)) := by
      funext t
      simp [revolve,head_rule,g]
    rw [e,show deriv (fun t => g (z 0+t)) = (fun t => deriv g (z 0+t)) from
      funext (deriv_comp_const_add g _),deriv_comp_const_add,add_zero]
  · apply Finset.sum_congr rfl
    intro i _
    rw [slice_second hu,slice_second hv]
    have e : (fun t : ℝ => revolve U (z+t • EuclideanSpace.single i.succ 1)) =
        (fun t => v (transverse z + t • EuclideanSpace.single i 1)) := by
      funext t
      simp [revolve,tail_rule,v]
    rw [e]

/-- Transformed two-variable operator, with the transverse radius as the
second coordinate and the physical dimension as the first argument. -/
def axisP (N : ℕ) (V : ℝ → ℝ → ℂ) (x r : ℝ) :=
  -deriv (deriv (fun t => V t r)) x - deriv (deriv (V x)) r - V x r +
    ((((N:ℂ)-2)*(N-4)/4)/(r:ℂ)^2) * V x r

theorem axis_conjugate (hz : 0 < ‖transverse z‖)
    (hu : ContDiffAt ℝ 2 (revolve U) z) (hf : ContDiffAt ℝ 2 (U (z 0)) ‖transverse z‖) :
    let m := ((n:ℝ)-1)/2
    let r := ‖transverse z‖
    axisP (n+1) (fun x => weighted m (U x)) (z 0) r =
      (↑(r ^ m : ℝ) : ℂ) * (-lap (revolve U) z - revolve U z) := by
  intro m r
  have hm : DifferentiableAt ℝ (deriv (U (z 0))) r :=
    ((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt
      (by simp)).clm_apply (differentiableAt_const (1:ℝ))
  have h := conjugate_radial m hz ((hf.eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)) hm
  have h1 : 2*(m:ℂ) = (n:ℂ)-1 := by unfold m;push_cast;ring
  have h2 : (((↑(n+1:ℕ):ℂ)-2)*((↑(n+1:ℕ):ℂ)-4)/4) = (m:ℂ)*(m-1) := by
    unfold m;push_cast;ring
  have h3 : deriv (deriv (fun t => weighted m (U t) r)) (z 0) =
      (↑(r ^ m : ℝ) : ℂ) * deriv (deriv (fun t => U t r)) (z 0) := by
    simp only [weighted,deriv_const_mul_field']
  rw [axisP,h3,h2,axis_lap hz hu hf]
  rw [h1] at h
  unfold weighted revolve
  unfold weighted at h
  unfold r
  linear_combination h

end Rotating
#print axioms Rotating.axis_conjugate
