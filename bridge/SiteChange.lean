import MoveChange
import MoveSource
import SiteSolve

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

variable {q : Params} {V : Set Plane}

def work (q : Params) := domain a.radius \ home q '' a.K

theorem work_iff (q : Params) (x : Plane) :
    changeMap g q x ∈ a.work q ↔ x ∈ a.Ω := by
  have eq : (changeMap g q x ∈ home q '' a.K) ↔ x ∈ home (center g) '' a.K := by
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,(changeMap g q).injective ((change_round g q z).trans he)⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(change_round g q z).symm⟩
  have hr : A < a.radius := a.device.large.trans a.extra
  have hv : changeMap g q x ∈ domain a.radius ↔ x ∈ domain a.radius := by
    rw [domain,mem_ball_zero_iff,mem_ball_zero_iff]
    by_cases hx : A ≤ ‖x‖
    · rw [change_fixed _ _ hx]
    refine iff_of_true ?_ ((not_le.mp hx).trans hr)
    by_contra! h'
    have ht := change_fixed g q (hr.le.trans h')
    exact hx (((changeMap g q).injective ht) ▸ hr.le.trans h')
  simp only [work,Ω,Set.mem_sdiff,hv,eq]

def chart (h : Valid q) (e : V = a.work q) : Change a.b.B a.Ω V where
  F := changeMap g q
  proper := ⟨(a.small.change_diff h).1,(a.small.change_diff h).2,
    A,fun _ he => change_fixed _ _ he⟩
  fixed x he := change_fixed _ _ (a.bound.le.trans he)
  open_ref := a.cfg.1
  open_new := e.symm ▸ (isOpen_ball.sdiff ((home q).isClosedMap _ a.closed))
  bounded_ref := isBounded_ball.subset sdiff_subset
  bounded_new := by rw [e]; exact isBounded_ball.subset sdiff_subset
  pre := by rw [e];exact fun x hx => (a.work_iff q x).mp hx
  post := by
    rw [e]
    intro x hx
    have he := (a.work_iff q _).mpr (show (changeMap g q).symm x ∈ a.Ω from hx)
    rwa [(changeMap g q).apply_symm_apply] at he

def clip (x : Plane) := (a.device.frame.project x).val 1

theorem y_all {z : TurnControl} (h : Valid z.1) :
    ∀ᵐ x, a.device.Y z x = a.clip (changeMap g z.1 x) ∧ a.device.beta x = 1 := by
  filter_upwards [a.device.beta_ae,Incident.coord_ae a.device.frame.project
    (a.device.val 1 z)] with x hb hy
  refine ⟨hy.trans ?_,hb⟩
  by_cases hx : A ≤ ‖x‖
  · rw [change_fixed _ _ hx]
    let p := a.device.frame.project x
    have hm : A ≤ ‖p.val‖ := by
      rw [show p.val = (Motion.clamp a.device.frame.pos x).val from rfl,Motion.clamp_norm]
      exact le_min a.device.large.le hx
    change p.val 1 + a.device.frame.field p.val (Setup.offset g z) 1 = p.val 1
    simp [a.device.frame.fixed p.val hm]
  have hs : ‖x‖ ≤ a.b.S := (not_le.mp hx).le.trans a.device.large.le
  rw [a.device.agrees h hs 1]
  have ht : ‖changeMap g z.1 x‖ ≤ a.b.S := by
    by_contra! hh
    have h' := change_fixed g z.1 (a.device.large.le.trans hh.le)
    exact hh.not_ge (by rwa [(changeMap g z.1).injective h'])
  exact congrArg (fun v : Plane => v 1) (Motion.clamp_in a.device.frame.pos ht).symm

theorem lift_fixed (q : Params) (x : Plane) : a.b.δ (changeMap g q x) = a.b.δ x := by
  by_cases hx : A ≤ ‖x‖
  · rw [change_fixed _ _ hx]
  rw [a.b.signed_inside ((not_le.mp hx).le.trans a.bound.le)]
  apply a.b.signed_inside
  by_contra! hh
  have ht := change_fixed g q (a.bound.le.trans hh.le)
  rw [(changeMap g q).injective ht] at hh
  exact hx (a.bound.le.trans hh.le)

end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.chart
#print axioms Rotating.Shape.Site.y_all
#print axioms Rotating.Shape.Site.lift_fixed
