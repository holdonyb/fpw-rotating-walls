import ShapeBand

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def nearCut : ContDiffBump (0:ℂ) :=
  ⟨a-width/2,a,by linarith [ha,width_lt],by linarith [width_pos]⟩
def farCut : ContDiffBump (0:ℂ) :=
  ⟨baseRadius,baseRadius+width/2,baseRadius_pos,by linarith [width_pos]⟩
def gate (z : ℂ) := farCut z * (1-nearCut z)
def response (z : ℂ) : Reader := gate z • across z

variable {z : ℂ}
theorem gate_smooth : ContDiff ℝ 1 gate :=
  (contDiff_infty.mp farCut.contDiff 1).mul
    (contDiff_const.sub (contDiff_infty.mp nearCut.contDiff 1))

theorem gate_eq (hz : z ∈ ringSet) : gate z = 1 := by
  have hn : nearCut z = 0 :=
    nearCut.zero_of_le_dist (by rw [dist_zero_right];exact hz.1)
  have hf : farCut z = 1 :=
    farCut.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right];exact hz.2)
  rw [gate,hn,hf,sub_zero,one_mul]

theorem gate_sub : tsupport gate ⊆ {z | a-width/2 ≤ ‖z‖ ∧ ‖z‖ ≤ baseRadius+width/2} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro z hz
  change a-width/2 ≤ ‖z‖ ∧ ‖z‖ ≤ baseRadius+width/2
  constructor
  · by_contra! h
    have hn : nearCut z = 1 :=
      nearCut.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right];exact h.le)
    exact hz (by rw [gate,hn,sub_self,mul_zero])
  by_contra! h
  have hf : farCut z = 0 := farCut.zero_of_le_dist (by rw [dist_zero_right];exact h.le)
  exact hz (by rw [gate,hf,zero_mul])

theorem gate_bound : tsupport gate ⊆ ball (0:ℂ) A := by
  intro z hz
  rw [mem_ball_zero_iff]
  linarith [(gate_sub hz).2,width_A,width_pos]

theorem response_smooth : ContDiff ℝ 1 response := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : z ∈ tsupport gate
  · have hl := (gate_sub h).1
    have hh := (gate_sub h).2
    exact gate_smooth.contDiffAt.smul
      (open_wide (by linarith [width_pos]) (by linarith [width_pos]))
  apply (contDiffAt_const (c := (0 : Reader))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport gate).isOpen_compl.mem_nhds h] with w hw
  rw [response,image_eq_zero_of_notMem_tsupport hw]
  exact zero_smul ℝ (across w)

def roundPoint (x t : ℝ) := (a:ℂ) * Complex.exp (coord x t)
theorem norm_round (x t : ℝ) : ‖roundPoint x t‖ = a * Real.exp x := by
  rw [roundPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    Complex.norm_exp,coord_re]

theorem round_mem {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) : roundPoint x t ∈ ringSet := by
  unfold ringSet
  rw [mem_setOf_eq,norm_round]
  exact ⟨le_mul_of_one_le_right ha.le (Real.one_le_exp_iff.mpr hx.1),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) ha.le⟩

theorem response_at {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) (g : Space) :
    response (roundPoint x t) g = jet (coeff L s g) 0 (coord x t) := by
  have h := round_mem hx t
  have he : Complex.exp (coord x t) = roundPoint x t / (a:ℂ) := by
    rw [roundPoint,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  rw [response,gate_eq h,one_smul,(across_eq h).1,Q_at h (by decide) he,
    apply_J (coord_mem hx t) (by decide)]

theorem shift_point {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) (g : Space) :
    roundPoint x t * (1 + response (roundPoint x t) g) = point g x t := by
  rw [response_at hx]
  rfl

end Rotating.Shape
#print axioms Rotating.Shape.response_smooth
#print axioms Rotating.Shape.shift_point
