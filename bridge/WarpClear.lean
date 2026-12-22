import WarpLayout
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout)

open TraceReader.LogMap
def reach (i : l.Index) := l.rad a i * Real.exp (2*l.gap i)
def ray (i : l.Index) (x t : ℝ) := spir (l.origin i) (l.rad a i) (x,t)

theorem reach_main : l.reach none = baseRadius := rfl
theorem reach_small (j : Fin l.N) : l.reach (some j) < 3/10 := by
  change microRadius l.M j * Real.exp (2*(Real.log (11/10)/2)) < _
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),Real.exp_log (by norm_num)]
  linarith [l.geo.radius_lt j]

theorem away {j : Fin l.N} {z : ℂ} (hz : dist z (ringCenter j) ≤ l.reach (some j)) :
    A < ‖z‖ ∧ ‖z‖ ≤ l.stage.B := by
  have hb := hz.trans_lt (l.reach_small j)
  rw [dist_eq_norm] at hb
  have hd := abs_le.mp (abs_norm_sub_norm_le z (ringCenter j))
  rw [norm_ringCenter] at hd
  change A < ‖z‖ ∧ ‖z‖ ≤ ringRadius l.N + 3
  constructor <;> linarith [l.geo.ring_large,hA]

theorem across_fixed (q : Params) {j : Fin l.N} {z : ℂ}
    (hz : dist z (ringCenter j) ≤ l.reach (some j)) : place q z = E z :=
  place_fixed q (l.away hz).1.le

theorem shield {i : l.Index} {z : ℂ} (hz : dist z (l.origin i) ≤ l.reach i) :
    ‖z‖ ≤ l.stage.B := by
  cases i with
  | none =>
    change dist z 0 ≤ baseRadius at hz
    rw [dist_zero_right] at hz
    exact hz.trans (hRA.trans l.bound).le
  | some j => exact (l.away hz).2

theorem center_inside (j : Fin l.N) : ringCenter j ∈ microClosedDisk l.M j :=
  mem_closedBall_self (l.geo.radius_pos j).le

theorem isolated {i : l.Index} {z : ℂ} (hz : dist z (l.origin i) ≤ l.reach i)
    (j : l.Index) (hne : i ≠ j) : z ∉ closure (l.panel a j) := by
  rw [panel_closed _ ha]
  intro h
  cases i with
  | none =>
    change dist z 0 ≤ baseRadius at hz
    rw [dist_zero_right] at hz
    cases j with
    | none => exact hne rfl
    | some j => linarith [l.geo.outside j z h,hRA,hA]
  | some i =>
    cases j with
    | none =>
      have ht : ‖z‖ ≤ a := mem_closedBall_zero_iff.mp h
      exact (l.away hz).1.not_ge (ht.trans (hab.le.trans hbA))
    | some j =>
      have hg := l.geo.pair_gap i j (fun e => hne (congrArg some e))
        _ (l.center_inside i) _ h
      rw [dist_comm] at hg
      exact hg.not_gt (hz.trans_lt (l.reach_small i))

theorem ray_dist (i : l.Index) (x t : ℝ) :
    dist (l.ray i x t) (l.origin i) = l.rad a i * Real.exp x := by
  rw [dist_eq_norm]
  exact norm_spir _ (l.rad_pos ha i) _ _

theorem ray_central (x t : ℝ) : l.ray none x t = roundPoint x t := central_spir _ _

theorem on_inner (i : l.Index) (t : ℝ) :
    l.ray i 0 t ∈ closure (l.round a) := by
  rw [round_eq,closure_iUnion_of_finite]
  apply mem_iUnion.mpr
  exact ⟨i,by rw [panel_closed _ ha,mem_closedBall,ray_dist,Real.exp_zero,mul_one]⟩

theorem ray_le (i : l.Index) {x : ℝ} (hx : x ≤ 2*l.gap i) (t : ℝ) :
    dist (l.ray i x t) (l.origin i) ≤ l.reach i := by
  rw [ray_dist,reach]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (l.rad_pos ha _).le

theorem ray_clear (i : l.Index) {x : ℝ} (hx : x ∈ Ioc 0 (2*l.gap i)) (t : ℝ) :
    l.ray i x t ∉ closure (l.round a) := by
  rw [round_eq,closure_iUnion_of_finite]
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  by_cases e : i = j
  · subst j
    rw [panel_closed _ ha,mem_closedBall,ray_dist] at hj
    exact hj.not_gt (lt_mul_of_one_lt_right (l.rad_pos ha _) (Real.one_lt_exp_iff.mpr hx.1))
  exact l.isolated (l.ray_le i hx.2 t) j e hj

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.ray_clear
#print axioms Rotating.Shape.Layout.shield
