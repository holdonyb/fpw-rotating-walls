import WarpClear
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

open Energy.Dilation

theorem round_closed {r : ℝ} (hr : 0 < r) (hu : r ≤ A) :
    closure (l.round r) ⊆ closedBall (0:ℂ) l.stage.B := by
  rw [round_eq,closure_iUnion_of_finite]
  apply iUnion_subset
  intro i
  rw [panel_closed _ hr]
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  cases i with
  | none => exact (mem_closedBall_zero_iff.mp hz).trans (hu.trans l.bound.le)
  | some j =>
    apply (l.away (j := j) _).2
    apply (mem_closedBall.mp hz).trans
    exact le_mul_of_one_le_right (l.rad_pos ha (some j)).le
      (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (l.gap_pos _).le))

theorem body_bound (q : Params) {r : ℝ} (hr : 0 < r) (hu : r ≤ A) :
    closure (l.body q r) ⊆ closedBall 0 l.stage.B := by
  rw [body_closed]
  rintro _ ⟨z,hz,rfl⟩
  exact mem_closedBall_zero_iff.mpr (place_le _ l.bound.le
    (mem_closedBall_zero_iff.mp (l.round_closed hr hu hz)))

theorem holes_closed : IsClosed l.holes :=
  E.toHomeomorph.isClosedMap _ isClosed_closure

theorem holes_bound : l.holes ⊆ closedBall 0 l.stage.B := by
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_zero_right,norm_E]
  exact mem_closedBall_zero_iff.mp (l.round_closed ha (hab.le.trans hbA) hz)

def normal (q : Params) {r : ℝ} (hr : 0 < r) (i : l.Index) : Plane ≃ₜ Plane :=
  (place q).symm.trans ((Homeomorph.subRight (l.origin i)).trans
    (E.toHomeomorph.trans (dil (l.rad r i) (l.rad_pos hr i)).symm.toHomeomorph))

theorem normal_eq (q : Params) {r : ℝ} (hr : 0 < r) (i : l.Index) :
    l.disk q r i = l.normal q hr i ⁻¹' ball 0 1 := by
  ext y
  rw [disk,(place q).image_eq_preimage_symm,mem_preimage,panel,mem_ball,dist_eq_norm,
    mem_preimage,mem_ball,dist_zero_right]
  change _ ↔ ‖(l.rad r i)⁻¹ • E ((place q).symm y - l.origin i)‖ < 1
  rw [norm_smul,norm_E,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (l.rad_pos hr i)),
    inv_mul_lt_iff₀ (l.rad_pos hr i),mul_one]

theorem normal_diff {q : Params} (hq : Valid q) {r : ℝ} (hr : 0 < r) (i : l.Index) :
    ContDiff ℝ 1 (l.normal q hr i) ∧ ContDiff ℝ 1 (l.normal q hr i).symm := by
  let D := dil (l.rad r i) (l.rad_pos hr i)
  constructor
  · exact D.symm.contDiff.comp (E.contDiff.comp
      ((E.symm.contDiff.comp hq.spec.2.2).sub contDiff_const))
  exact hq.spec.2.1.comp (E.contDiff.comp
    ((E.symm.contDiff.comp D.contDiff).add contDiff_const))

theorem configured (g : Space) :
    ∃ R > l.stage.S, l.stage.rings.Configured
      (domain R \ home (center g) '' l.holes) l.stage.m l.stage.outer := by
  rw [holes_eq,body_eq]
  apply Energy.ReturnRings.install l.stage.pos
  · exact fun i => ⟨_,l.normal_eq _ ha i⟩
  · exact l.disk_sep _ ha (hab.le.trans hbA)
  rw [← body_eq]
  exact l.body_bound _ ha (hab.le.trans hbA)

def site {g : Space} (hg : Good g) : Site g where
  b := l.stage
  small := hg
  bound := l.bound
  K := l.holes
  closed := l.holes_closed
  size := l.holes_bound
  radius := (l.configured g).choose
  extra := (l.configured g).choose_spec.1
  config := (l.configured g).choose_spec.2

theorem site_V {g : Space} (hg : Good g) (q : Params) :
    (l.site hg).V q = domain l.stage.radius \ closure (l.body q a) := by
  rw [← holes_eq]
  rfl

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.site
#print axioms Rotating.Shape.Layout.normal_diff
