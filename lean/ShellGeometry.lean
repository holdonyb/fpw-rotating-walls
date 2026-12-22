import ShellTransfer

noncomputable section
namespace Rotating.Shell
open Set MeasureTheory Metric

structure Annuli where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  first : a ≤ b
  gap : b < c
  second : c ≤ d

def annulus (a b : ℝ) := {x : Point 2 | ‖x‖ ∈ Icc a b}

theorem compact_annulus (a b : ℝ) : IsCompact (annulus a b) := by
  apply (isCompact_closedBall (0:Point 2) b).of_isClosed_subset
  · exact isClosed_Icc.preimage continuous_norm
  · intro x hx
    rw [mem_closedBall,dist_zero_right]; exact hx.2

namespace Annuli
variable (r : Annuli)

abbrev Inner := ↥(annulus r.a r.b)
abbrev Outer := ↥(annulus r.c r.d)

instance : CompactSpace r.Inner := isCompact_iff_compactSpace.mp (compact_annulus _ _)
instance : CompactSpace r.Outer := isCompact_iff_compactSpace.mp (compact_annulus _ _)

def bands : Bands r.Inner r.Outer where
  D := ⟨fun p => ‖p.1.val - p.2.val‖,by fun_prop⟩
  y := ⟨fun x => x.val 1,by fun_prop⟩
  z := ⟨fun t => t.val 1,by fun_prop⟩
  lo := r.c - r.b
  hi := r.b + r.d
  M := r.d
  pos := sub_pos.mpr r.gap
  sep := by
    rintro ⟨x,t⟩
    change ‖x.val-t.val‖ ∈ Icc (r.c-r.b) (r.b+r.d)
    have h := norm_sub_norm_le t.val x.val
    rw [norm_sub_rev] at h
    exact ⟨(sub_le_sub t.property.1 x.property.2).trans h,
      (norm_sub_le _ _).trans (add_le_add x.property.2 t.property.2)⟩
  left := by
    intro x
    exact (abs_le.mp ((PiLp.norm_apply_le x.val 1).trans
      (x.property.2.trans (r.gap.le.trans r.second)))).1
  right := by
    intro t
    exact (abs_le.mp ((PiLp.norm_apply_le t.val 1).trans t.property.2)).1

theorem axis_clear {R : ℝ} (h : r.d < R) (x : r.Inner) (t : r.Outer) :
    0 < R + x.val 1 ∧ 0 < R + t.val 1 := by
  have h1 : -r.d ≤ x.val 1 := r.bands.left x
  have h2 : -r.d ≤ t.val 1 := r.bands.right t
  constructor <;> linarith

end Annuli
end Rotating.Shell
#print axioms Rotating.Shell.Annuli.axis_clear