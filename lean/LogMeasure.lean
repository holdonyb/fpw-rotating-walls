import CurveField
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Set Filter Topology Metric Energy
open scoped Real ENNReal
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 4096

namespace LogMap

def rect (T : ℝ) := Ioo 0 T ×ˢ Ioc (-π) π
def toAngle : ℝ × ℝ → ℝ × Angle := Prod.map id (fun t : ℝ => (t : Angle))
def logCoord (p : ℝ × ℝ) := (p.1 : ℂ) + (p.2 : ℂ)*Complex.I

theorem rect_meas (T : ℝ) : MeasurableSet (rect T) := measurableSet_Ioo.prod measurableSet_Ioc
theorem toAngle_meas : Measurable toAngle := measurable_id.prodMap AddCircle.measurable_mk'

theorem comparison (T : ℝ) :
    StripMeasure.restrict (band T) ≤
      Measure.map toAngle ((volume : Measure (ℝ × ℝ)).restrict (rect T)) := by
  have h : MeasurePreserving (fun t : ℝ => (t : Angle))
      (volume.restrict (Ioc (-π) π)) volume := by
    simpa only [show -π+2*π = π by ring] using AddCircle.measurePreserving_mk (2*π) (-π)
  have hv := ((MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod h).map_eq
  rw [Measure.prod_restrict] at hv
  rw [show Measure.map toAngle ((volume : Measure (ℝ × ℝ)).restrict (rect T)) =
    (volume.restrict (Ioo 0 T)).prod (volume : Measure Angle) from hv]
  unfold StripMeasure band angular
  rw [← Measure.restrict_prod_eq_prod_univ,AddCircle.volume_eq_smul_haarAddCircle,
    Measure.prod_smul_right]
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (2*π) := by
    rw [← ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  apply Measure.le_iff.mpr
  intro s _
  rw [Measure.smul_apply,smul_eq_mul]
  exact le_mul_of_one_le_left' h1

theorem logCoord_eq : logCoord = Complex.measurableEquivRealProd.symm := by
  funext p
  apply Complex.ext <;> simp [logCoord]

theorem coords_preserve : MeasurePreserving logCoord volume volume :=
  logCoord_eq.symm ▸ Complex.volume_preserving_equiv_real_prod.symm

def unit (t : Angle) := (AddCircle.toCircle t : ℂ)
theorem unit_real (t : ℝ) : unit t = FPW.wallPhase t := by
  unfold unit FPW.wallPhase
  rw [AddCircle.toCircle_apply_mk,div_self (by positivity : 2*π ≠ 0),one_mul]
  rfl
theorem unit_cont : Continuous unit := continuous_subtype_val.comp AddCircle.continuous_toCircle
def spir (c : ℂ) (r : ℝ) (p : ℝ × Angle) := c + (r:ℂ) * Complex.exp (p.1:ℂ) * unit p.2
def ringMap (c : ℂ) (r : ℝ) (z : ℂ) := c + (r:ℂ) * Complex.exp z

theorem spir_cont (c : ℂ) (r : ℝ) : Continuous (spir c r) := by
  unfold spir
  exact continuous_const.add ((continuous_const.mul (by fun_prop)).mul
    (unit_cont.comp continuous_snd))

theorem spir_real (c : ℂ) (r x t : ℝ) :
    spir c r (x,t) = ringMap c r (logCoord (x,t)) := by
  rw [spir,ringMap,logCoord,unit_real,FPW.wallPhase,Complex.exp_add,mul_assoc]

end LogMap
end Rotating.TraceReader
#print axioms Rotating.TraceReader.LogMap.comparison
#print axioms Rotating.TraceReader.LogMap.coords_preserve
#print axioms Rotating.TraceReader.LogMap.spir_real
