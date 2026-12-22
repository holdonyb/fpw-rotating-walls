import LogMeasure
noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Set Filter Topology Metric Energy
open scoped Real ENNReal
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 4096

namespace LogMap
variable {c : ℂ} {r T : ℝ}

def strip (T : ℝ) : Set ℂ := Complex.measurableEquivRealProd ⁻¹' rect T

theorem strip_meas (T : ℝ) : MeasurableSet (strip T) :=
  Complex.measurableEquivRealProd.measurable (rect_meas T)

theorem coord_map (T : ℝ) :
    Measure.map logCoord ((volume : Measure (ℝ × ℝ)).restrict (rect T)) =
      volume.restrict (strip T) := by
  have he : logCoord ⁻¹' strip T = rect T := by
    ext p
    simp [strip,logCoord_eq]
  conv_rhs => rw [← coords_preserve.map_eq,Measure.restrict_map coords_preserve.measurable
    (strip_meas T),he]

theorem ring_diff (c : ℂ) (r : ℝ) : ContDiff ℝ 1 (ringMap c r) := by
  unfold ringMap;fun_prop

theorem derivative (c : ℂ) (r : ℝ) (z w : ℂ) :
    fderiv ℝ (ringMap c r) z w = w * ((r:ℂ)*Complex.exp z) := by
  have hd := (((Complex.hasDerivAt_exp z).const_mul (r:ℂ)).const_add c).hasFDerivAt.restrictScalars ℝ
  rw [show ringMap c r = (fun z => c + (r:ℂ) * Complex.exp z) from rfl,hd.fderiv]
  rfl

theorem regular (c : ℂ) (hr : 0 < r) (z : ℂ) :
    0 < |(fderiv ℝ (ringMap c r) z).det| := by
  let L := (fderiv ℝ (ringMap c r) z).toLinearMap
  have hv : (r:ℂ)*Complex.exp z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hb : Function.Bijective L := by
    constructor
    · intro u v he
      apply mul_right_cancel₀ hv
      rw [← derivative,← derivative]
      exact he
    intro u
    refine ⟨u / ((r:ℂ)*Complex.exp z),?_⟩
    exact (derivative _ _ _ _).trans (div_mul_cancel₀ u hv)
  exact abs_pos.mpr (LinearEquiv.ofBijective L hb).isUnit_det'.ne_zero

theorem injective (c : ℂ) (hr : 0 < r) (T : ℝ) :
    InjOn (ringMap c r) (strip T) := by
  intro z hz w hw h
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi hz.2.1 hz.2.2 hw.2.1 hw.2.2
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel h)

theorem det_min (c : ℂ) (hr : 0 < r) (T : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ strip T, m ≤ |(fderiv ℝ (ringMap c r) z).det| := by
  let R := |T| + π
  have hr' : 0 < R := by unfold R; positivity
  have hc : Continuous (fun z => |(fderiv ℝ (ringMap c r) z).det|) :=
    (ContinuousLinearMap.continuous_det.comp
      ((ring_diff c r).continuous_fderiv one_ne_zero)).abs
  obtain ⟨z,_,h⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn
    (nonempty_closedBall.mpr hr'.le) hc.continuousOn
  refine ⟨_,regular c hr z,fun w hw => h ?_⟩
  rw [mem_closedBall,dist_zero_right]
  have he : w.re ∈ Ioo 0 T ∧ w.im ∈ Ioc (-π) π := hw
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add
    (by rw [abs_of_pos he.1.1];exact he.1.2.le.trans (le_abs_self T))
    (abs_le.mpr ⟨he.2.1.le,he.2.2⟩))

end LogMap
end Rotating.TraceReader
#print axioms Rotating.TraceReader.LogMap.coord_map
#print axioms Rotating.TraceReader.LogMap.det_min
#print axioms Rotating.TraceReader.LogMap.injective
