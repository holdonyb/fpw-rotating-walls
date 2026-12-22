import ShapeCut
import PlaneTransfer

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
open Energy Energy.PlaneTransfer
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def middleCut : ContDiffBump (0:ℂ) :=
  ⟨b,baseRadius,hb,b_lt_baseRadius⟩
def liftCut (z : ℂ) := farCut z * (1-middleCut z)

theorem liftCut_smooth : ContDiff ℝ 1 liftCut :=
  (contDiff_infty.mp farCut.contDiff 1).mul
    (contDiff_const.sub (contDiff_infty.mp middleCut.contDiff 1))

theorem liftCut_zero {z : ℂ} (hz : ‖z‖ ≤ b) : liftCut z = 0 := by
  have h : middleCut z = 1 :=
    middleCut.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right];exact hz)
  rw [liftCut,h,sub_self,mul_zero]

theorem liftCut_end {z : ℂ} (hz : ‖z‖ = baseRadius) : liftCut z = 1 := by
  have h : middleCut z = 0 :=
    middleCut.zero_of_le_dist (by rw [dist_zero_right];exact hz.ge)
  have f : farCut z = 1 :=
    farCut.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right];exact hz.le)
  rw [liftCut,h,f,sub_zero,mul_one]

abbrev Knob := ℂ × ((Space × Space) × Plane)
def c₀ : Knob →L[ℝ] ℂ := ContinuousLinearMap.fst ..
def c₁ : Knob →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Space Space).comp
  ((ContinuousLinearMap.fst ℝ (Space × Space) Plane).comp (ContinuousLinearMap.snd ..))
def c₂ : Knob →L[ℝ] Space := (ContinuousLinearMap.snd ℝ Space Space).comp
  ((ContinuousLinearMap.fst ℝ (Space × Space) Plane).comp (ContinuousLinearMap.snd ..))
def c₃ : Knob →L[ℝ] ℂ := E.symm.toContinuousLinearMap.comp
  ((ContinuousLinearMap.snd ℝ (Space × Space) Plane).comp (ContinuousLinearMap.snd ..))

def scale : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

def move (z : ℂ) : Knob →L[ℝ] ℂ :=
  (scale z).comp (gate z • c₀ + ((response z).comp c₁ +
    (scale Complex.I).comp ((response z).comp c₂))) + liftCut z • c₃

theorem move_diff : ContDiff ℝ 1 move := by
  have ha : ContDiff ℝ 1 (fun z => gate z • c₀) := gate_smooth.smul contDiff_const
  have hb : ContDiff ℝ 1 (fun z => (response z).comp c₁) :=
    response_smooth.clm_comp contDiff_const
  have hc : ContDiff ℝ 1 (fun z => (response z).comp c₂) :=
    response_smooth.clm_comp contDiff_const
  have hd : ContDiff ℝ 1 (fun z => (scale Complex.I).comp ((response z).comp c₂)) :=
    (contDiff_const (c := scale Complex.I)).clm_comp hc
  have he : ContDiff ℝ 1 (fun z => liftCut z • c₃) := liftCut_smooth.smul contDiff_const
  exact (scale.contDiff.clm_comp (ha.add (hb.add hd))).add he

theorem move_fixed {z : ℂ} (hz : A ≤ ‖z‖) : move z = 0 := by
  have hf : farCut z = 0 := farCut.zero_of_le_dist
    (by rw [dist_zero_right];change baseRadius + width/2 ≤ _;linarith [width_A,width_pos])
  apply ContinuousLinearMap.ext
  intro p
  simp [move,response,gate,liftCut,hf]

def mapField (x : Plane) : Knob →L[ℝ] Plane :=
  E.toContinuousLinearMap.comp (move (E.symm x))

theorem map_diff : ContDiff ℝ 1 mapField :=
  contDiff_const.clm_comp (move_diff.comp E.symm.contDiff)

theorem map_fixed {x : Plane} (hx : A ≤ ‖x‖) : mapField x = 0 := by
  have he : ‖E.symm x‖ = ‖x‖ := by rw [← norm_E,E.apply_symm_apply]
  rw [← he] at hx
  apply ContinuousLinearMap.ext
  intro p
  simp [mapField,move_fixed hx]

theorem map_compact : HasCompactSupport mapField := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) A)
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  exact map_fixed (le_of_not_ge hx)

end Rotating.Shape
#print axioms Rotating.Shape.map_diff
#print axioms Rotating.Shape.map_compact
