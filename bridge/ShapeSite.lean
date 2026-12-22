import ShapeCoeff
import FlatIdentify
import Stage

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

structure Site (g : Space) where
  b : Stage
  small : Good g
  bound : A < b.B
  K : Set Plane
  closed : IsClosed K
  size : K ⊆ closedBall 0 b.B
  radius : ℝ
  extra : b.S < radius
  config : b.rings.Configured (domain radius \ home (center g) '' K) b.m b.outer

namespace Site
variable {g : Space} (a : Site g)

def Ω := domain a.radius \ home (center g) '' a.K
def V (q : Params) := domain a.b.radius \ home q '' a.K
def device : Setup g a.b.S :=
  ⟨a.small,a.bound.trans (show a.b.B < a.b.S by unfold Stage.S; linarith)⟩

theorem cfg : a.b.rings.Configured a.Ω a.b.m a.b.outer := a.config
theorem op (q : Params) : IsOpen (a.V q) :=
  isOpen_ball.sdiff ((home q).isClosedMap _ a.closed)
theorem bounded (q : Params) : Bornology.IsBounded (a.V q) :=
  isBounded_ball.subset sdiff_subset

theorem hole_bound (q : Params) : home q '' a.K ⊆ closedBall 0 a.b.B := by
  rintro _ ⟨x,hx,rfl⟩
  by_contra he
  rw [mem_closedBall,dist_zero_right] at he
  have ht := fixed_inv q (a.bound.trans (not_le.mp he)).le
  rw [(home q).symm_apply_apply] at ht
  rw [← ht] at he
  exact he (mem_closedBall_zero_iff.mp (a.size hx))

theorem region (q : Params) : annulus a.b.lo a.b.high ⊆ a.V q := by
  intro x hx
  refine ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt a.b.high_lt),fun he => ?_⟩
  have ht : a.b.B+2 ≤ ‖x‖ := hx.1
  have hi := mem_closedBall_zero_iff.mp (a.hole_bound q he)
  linarith

theorem norm_lt {q : Params} {x : Plane} (h : x ∈ a.V q) : ‖x‖ < a.b.radius :=
  mem_ball_zero_iff.mp h.1

theorem inverse_lt {q : Params} {x : Plane} (h : changeMap g q x ∈ a.V q) :
    ‖x‖ < a.b.radius := by
  have ht := a.norm_lt h
  by_contra! he
  have hr : A < a.b.radius := a.bound.trans (by unfold Stage.radius;linarith)
  rw [change_fixed _ _ (hr.le.trans he)] at ht
  exact ht.not_ge he

theorem inside (q : Params) : changeMap g q ⁻¹' a.V q ⊆ a.Ω := by
  intro x hx
  refine ⟨mem_ball_zero_iff.mpr
    ((a.inverse_lt hx).trans (a.b.radius_lt.trans a.extra)),?_⟩
  rintro ⟨y,hy,rfl⟩
  exact hx.2 ⟨y,hy,(change_round g q y).symm⟩

theorem mask (q : Params) (x : Plane) (h : changeMap g q x ∈ a.V q) : a.b.k.a x = 1 :=
  a.b.one (a.inverse_lt h).le

theorem inner (q : Params) : EqOn (changeMap g q) id (annulus a.b.c.rIn a.b.c.rOut) :=
  fun _ hx => change_fixed _ _ ((a.bound.trans a.b.inner_start).le.trans hx.1)

theorem outer (q : Params) : EqOn (changeMap g q) id (annulus a.b.lo a.b.high) :=
  fun _ hx => change_fixed _ _ ((a.bound.trans
    (show a.b.B < a.b.lo by unfold Stage.lo;linarith)).le.trans hx.1)

theorem side {R : ℝ} (hr : a.b.radius < R) (q : Params) (x) (hx : x ∈ closure (a.V q)) :
    0 < R + x 1 := by
  have he := closure_minimal
    (show a.V q ⊆ closedBall 0 a.b.radius from
      Subset.trans sdiff_subset ball_subset_closedBall) isClosed_closedBall hx
  have ht := (PiLp.norm_apply_le x 1).trans (mem_closedBall_zero_iff.mp he)
  rw [Real.norm_eq_abs] at ht
  linarith [(abs_le.mp ht).1]

theorem quiet (z : TurnControl) : a.b.m.interiorDeformation (a.device.M z) :=
  a.device.interior (fun x hx => a.bound.trans
    ((show a.b.B < a.b.B+1/2 by linarith).trans (a.b.distant x hx))) z

theorem on_cut {z : TurnControl} (hz : Valid z.1) (x : Plane) (h : x ∈ tsupport ⇑a.b.δ) :
    a.device.val 0 z (a.device.frame.project x) = changeMap g z.1 x 0 ∧
    a.device.val 1 z (a.device.frame.project x) = changeMap g z.1 x 1 :=
  ⟨a.device.agrees hz (a.b.signed_bound h) 0,a.device.agrees hz (a.b.signed_bound h) 1⟩

end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.inside
#print axioms Rotating.Shape.Site.side
#print axioms Rotating.Shape.Site.quiet
