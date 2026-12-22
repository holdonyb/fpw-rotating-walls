import WarpPoints
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

structure Layout where
  M : ℝ
  N : ℕ
  geo : RingGeometry M (2*A) N

def place (q : Params) : ℂ ≃ₜ Plane := E.toHomeomorph.trans (home q)

theorem place_eq (q : Params) (z : ℂ) : place q z = home q (E z) := rfl

theorem place_fixed (q : Params) {z : ℂ} (hz : A ≤ ‖z‖) : place q z = E z :=
  fixed q (x := E z) (by rwa [norm_E])

theorem place_le (q : Params) {z : ℂ} {R : ℝ} (hR : A ≤ R) (hz : ‖z‖ ≤ R) :
    ‖place q z‖ ≤ R := by
  by_contra! h
  have hi := fixed_inv q (hR.trans h.le)
  rw [place_eq,(home q).symm_apply_apply] at hi
  rw [place_eq,← hi,norm_E] at h
  exact h.not_ge hz

theorem place_zero {q : Params} (h : Valid q) : place q 0 = 0 := by
  obtain ⟨⟨g,t⟩,v⟩ := q
  rw [place_eq,h.spec.1,act_eq,liftCut_zero (by simpa using hb.le)]
  simp

namespace Layout
variable (l : Layout)

def stage : Stage := ⟨ringRadius l.N + 3, by linarith [l.geo.ring_large,hA]⟩
theorem bound : A < l.stage.B := by
  change A < ringRadius l.N + 3
  linarith [l.geo.ring_large,hA]

abbrev Index := Option (Fin l.N)
def origin : l.Index → ℂ
  | none => 0
  | some j => ringCenter j
def rad (r : ℝ) : l.Index → ℝ
  | none => r
  | some j => microRadius l.M j
def gap : l.Index → ℝ
  | none => L
  | some _ => Real.log (11/10)/2

theorem rad_pos {r : ℝ} (hr : 0 < r) (i : l.Index) : 0 < l.rad r i := by
  cases i with
  | none => exact hr
  | some j => exact l.geo.radius_pos j

theorem gap_pos (i : l.Index) : 0 < l.gap i := by
  cases i with
  | none => exact hL
  | some j => exact div_pos (Real.log_pos (by norm_num : (1:ℝ) < 11/10)) (by norm_num)

def panel (r : ℝ) (i : l.Index) := ball (l.origin i) (l.rad r i)
def round (r : ℝ) := ball (0:ℂ) r ∪ microArray l.M l.N
def disk (q : Params) (r : ℝ) (i : l.Index) := place q '' l.panel r i
def body (q : Params) (r : ℝ) := place q '' l.round r
def holes := E '' closure (l.round a)

theorem round_eq (r : ℝ) : l.round r = ⋃ i, l.panel r i := by
  ext z
  rw [round,mem_union,microArray,mem_iUnion,mem_iUnion]
  constructor
  · rintro (h|⟨j,h⟩)
    · exact ⟨none,h⟩
    · exact ⟨some j,h⟩
  rintro ⟨_|j,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,h⟩

theorem body_eq (q : Params) (r : ℝ) : l.body q r = ⋃ i, l.disk q r i := by
  rw [body,round_eq,image_iUnion];rfl

theorem panel_closed {r : ℝ} (hr : 0 < r) (i : l.Index) :
    closure (l.panel r i) = closedBall (l.origin i) (l.rad r i) :=
  closure_ball _ (l.rad_pos hr i).ne'

theorem body_closed (q : Params) (r : ℝ) :
    closure (l.body q r) = place q '' closure (l.round r) :=
  ((place q).image_closure _).symm

theorem holes_eq (q : Params) : home q '' l.holes = closure (l.body q a) := by
  rw [body_closed,holes,image_image]
  rfl

theorem sep {r : ℝ} (hr : 0 < r) (hu : r ≤ A) (i j : l.Index) (hij : i ≠ j) :
    Disjoint (closure (l.panel r i)) (closure (l.panel r j)) := by
  rw [panel_closed _ hr,panel_closed _ hr]
  have aux (k : Fin l.N) : Disjoint (microClosedDisk l.M k) (closedBall 0 r) :=
    (l.geo.center_disjoint k).mono_right (closedBall_subset_closedBall (by linarith [hA]))
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact (aux _).symm
  · exact aux _
  · exact l.geo.pairwise_disjoint (fun h => hij (congrArg some h))

theorem disk_sep (q : Params) {r : ℝ} (hr : 0 < r) (hu : r ≤ A)
    (i j : l.Index) (hij : i ≠ j) :
    Disjoint (closure (l.disk q r i)) (closure (l.disk q r j)) := by
  rw [disk,disk,← (place q).image_closure,← (place q).image_closure]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact Set.disjoint_left.mp (l.sep hr hu i j hij) hx ((place q).injective he ▸ hy)

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.disk_sep
#print axioms Rotating.Shape.Layout.holes_eq
