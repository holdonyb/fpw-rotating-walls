import ShapeReflection

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def width := min a (baseRadius-a) / 2
theorem width_pos : 0 < width := _root_.half_pos (lt_min ha (sub_pos.mpr (hab.trans b_lt_baseRadius)))
theorem width_lt : width < a :=
  (half_lt_self (lt_min ha (sub_pos.mpr (hab.trans b_lt_baseRadius)))).trans_le (min_le_left _ _)
theorem width_gap : a+width < baseRadius := by
  have h : width < baseRadius-a :=
    (half_lt_self (lt_min ha (sub_pos.mpr (hab.trans b_lt_baseRadius)))).trans_le (min_le_right _ _)
  linarith
theorem width_A : baseRadius + width < A := by linarith [width_gap,h2RA,ha]

def lower : Set ℂ := {z | a-width ≤ ‖z‖ ∧ ‖z‖ ≤ a}
def upper : Set ℂ := {z | baseRadius ≤ ‖z‖ ∧ ‖z‖ ≤ baseRadius+width}
def wide : Set ℂ := (lower ∪ ringSet) ∪ upper

def across (z : ℂ) : Reader :=
  if ‖z‖ < a then extension a z else if baseRadius < ‖z‖ then extension baseRadius z else Q 0 z

def Dacross (z : ℂ) : LinearJet :=
  if ‖z‖ < a then Dext a z else if baseRadius < ‖z‖ then Dext baseRadius z else dQ z

variable {z : ℂ}
theorem across_eq (hz : z ∈ ringSet) : across z = Q 0 z ∧ Dacross z = dQ z := by
  simp only [across,Dacross,not_lt.mpr hz.1,not_lt.mpr hz.2,if_false,and_self]

theorem on_lower (hz : z ∈ lower) : across z = extension a z ∧ Dacross z = Dext a z := by
  rcases hz.2.eq_or_lt with he|he
  · obtain ⟨h₁,h₂⟩ := across_eq (show z ∈ ringSet from ⟨he.ge,he.trans_le (hab.trans b_lt_baseRadius).le⟩)
    exact ⟨h₁.trans (seam ha he).1.symm,h₂.trans (seam ha he).2.symm⟩
  simp [across,Dacross,he]

theorem on_upper (hz : z ∈ upper) :
    across z = extension baseRadius z ∧ Dacross z = Dext baseRadius z := by
  rcases hz.1.eq_or_lt with he|he
  · obtain ⟨h₁,h₂⟩ := across_eq (show z ∈ ringSet from ⟨(hab.trans b_lt_baseRadius).le.trans_eq he,he.ge⟩)
    exact ⟨h₁.trans (seam baseRadius_pos he.symm).1.symm,
      h₂.trans (seam baseRadius_pos he.symm).2.symm⟩
  simp [across,Dacross,he,not_lt.mpr ((hab.trans b_lt_baseRadius).trans he).le]

theorem lower_smooth : COne across Dacross lower := by
  have hn : ∀ z ∈ lower, z ≠ 0 :=
    fun _ h => norm_pos_iff.mp ((sub_pos.mpr width_lt).trans_le h.1)
  refine (extension_smooth (r := a) hn ?_ ?_).congr (fun _ h => (on_lower h).1)
    (fun _ h => (on_lower h).2)
  · intro z hz
    unfold ringSet
    simp only [mem_setOf_eq,project_norm ha (hn z hz)]
    exact ⟨le_rfl,(hab.trans b_lt_baseRadius).le⟩
  intro z hz
  have h := hz.2
  unfold ringSet
  rw [mem_setOf_eq,reflect_norm (hn z hz) (by linarith [ha])]
  constructor <;> linarith [hz.1,width_gap]

theorem upper_smooth : COne across Dacross upper := by
  have hn : ∀ z ∈ upper, z ≠ 0 :=
    fun _ h => norm_pos_iff.mp (baseRadius_pos.trans_le h.1)
  refine (extension_smooth (r := baseRadius) hn ?_ ?_).congr (fun _ h => (on_upper h).1)
    (fun _ h => (on_upper h).2)
  · intro z hz
    unfold ringSet
    simp only [mem_setOf_eq,project_norm baseRadius_pos (hn z hz)]
    exact ⟨(hab.trans b_lt_baseRadius).le,le_rfl⟩
  intro z hz
  have h := hz.2
  unfold ringSet
  rw [mem_setOf_eq,reflect_norm (hn z hz) (by linarith [width_gap,ha])]
  constructor <;> linarith [hz.1,width_gap]

theorem across_smooth : COne across Dacross wide := by
  have hr : COne (Q 0) dQ ringSet := ⟨dQ_cont,fun _ hz => Q_deriv hz⟩
  have hl : IsClosed lower :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hu : IsClosed upper :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  exact COne.glue (hl.union ring_closed) hu
    (COne.glue hl ring_closed lower_smooth (hr.congr
      (fun _ h => (across_eq h).1) (fun _ h => (across_eq h).2))) upper_smooth

theorem open_wide (hl : a-width < ‖z‖) (hh : ‖z‖ < baseRadius+width) :
    ContDiffAt ℝ 1 across z := by
  apply across_smooth.local_smooth
  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hl hh)] with x hx
  rcases le_total ‖x‖ a with h|h
  · exact Or.inl (Or.inl ⟨hx.1.le,h⟩)
  rcases le_total ‖x‖ baseRadius with h'|h'
  · exact Or.inl (Or.inr ⟨h,h'⟩)
  exact Or.inr ⟨h',hx.2.le⟩

end Rotating.Shape
#print axioms Rotating.Shape.open_wide
