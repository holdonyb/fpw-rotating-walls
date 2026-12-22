import WarpAgree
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

variable {g u : Space} {t : ℝ} {q : Params} {r : ℝ}

theorem far_micro {z : ℂ} (hz : z ∈ closure (microArray l.M l.N)) : A ≤ ‖z‖ := by
  rw [microArray,closure_iUnion_of_finite] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  rw [closure_ball _ (l.geo.radius_pos i).ne'] at hi
  linarith [l.geo.outside i z hi,hA]

theorem split_body (q : Params) (r : ℝ) :
    l.body q r = (place q '' ball 0 r) ∪ E '' microArray l.M l.N := by
  rw [body,round,image_union]
  congr 1
  exact Set.EqOn.image_eq (fun _ h => place_fixed _ (l.far_micro (subset_closure h)))

theorem body_marked (hu : Valid (center u)) {φ : ℂ ≃ₜ ℂ} (hφ : Marked u φ) :
    l.body (center u) a = E '' (shapeDomain φ a ∪ microArray l.M l.N) := by
  rw [split_body,place_marked hu hφ,image_union]

theorem holes_spin (hu : Valid (center u)) (hq : Valid ((rotate t u,t),0)) :
    home (center u) '' l.holes = home ((rotate t u,t),0) '' l.holes := by
  rw [holes_eq,holes_eq,split_body,split_body,place_spin hu hq]

theorem holes_slide (hu : Valid ((u,t),0)) {v : Plane} (hq : Valid ((u,t),v)) :
    home ((u,t),0) '' l.holes = home ((u,t),v) '' l.holes := by
  rw [holes_eq,holes_eq,split_body,split_body,place_slide hu hq]

theorem disk_open (q : Params) (r : ℝ) (i : l.Index) : IsOpen (l.disk q r i) :=
  (place q).isOpenMap _ isOpen_ball

theorem body_open (q : Params) (r : ℝ) : IsOpen (l.body q r) := by
  rw [body_eq];exact isOpen_iUnion (l.disk_open q r)

theorem included (q : Params) : l.body q a ⊆ l.body q b :=
  image_mono (union_subset_union_left _ (ball_subset_ball hab.le))

theorem inner_nonempty (q : Params) : (l.body q a).Nonempty :=
  ⟨_,0,Or.inl (mem_ball_self ha),rfl⟩

theorem extra_point (q : Params) : ∃ y, y ∈ l.body q b ∧ y ∉ closure (l.body q a) := by
  let x := L/2
  have hx : x ∈ Ioc 0 (2*l.gap none) := by
    change L/2 ∈ Ioc 0 (2*L);constructor <;> linarith [hL]
  refine ⟨place q (l.ray none x 0),⟨_,Or.inl ?_,rfl⟩,?_⟩
  · rw [mem_ball_zero_iff,ray_central,norm_round,← gap_eq]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (half_lt_self hL)) ha
  rw [body_closed]
  rintro ⟨y,hy,hy'⟩
  exact l.ray_clear none hx 0 ((place q).injective hy' ▸ hy)

theorem strict (q : Params) :
    l.body q a ⊂ l.body q b ∧ closure (l.body q a) ⊂ closure (l.body q b) := by
  obtain ⟨y,hy,hn⟩ := l.extra_point q
  exact ⟨⟨l.included q,fun h => hn (subset_closure (h hy))⟩,
    ⟨closure_mono (l.included q),fun h => hn (h (subset_closure hy))⟩⟩

theorem micro_edge (q : Params) (i : Fin l.N) {r : ℝ} (hr : 0 < r) :
    frontier (l.disk q r (some i)) =
      range (fun t => E (circleMap (ringCenter i) (microRadius l.M i) t)) := by
  rw [l.border q hr]
  congr 1
  funext θ
  exact place_fixed _ (le_trans (by linarith [hA] : A ≤ 2*A+1)
    (l.geo.outside i _ (circleMap_mem_closedBall _ (l.geo.radius_pos i).le θ)))

theorem shared (q : Params) {y : Plane} (hy : y ∈ frontier (l.body q b)) :
    y ∈ frontier (l.body q a) ∨ y ∈ frontier (l.disk q b none) := by
  obtain ⟨i,hi⟩ := l.rim_part hy
  cases i with
  | none => exact Or.inr hi
  | some j =>
    have he : y ∈ frontier (l.disk q a (some j)) := hi
    refine Or.inl ⟨closure_mono (by rw [body_eq]; exact subset_iUnion _ (some j)) he.1,
      fun h => hy.2 (interior_mono (l.included q) h)⟩

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.shared
#print axioms Rotating.Shape.Layout.holes_spin
#print axioms Rotating.Shape.Layout.holes_slide
#print axioms Rotating.Shape.Layout.strict
