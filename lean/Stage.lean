import MotionMatrix
noncomputable section
namespace Rotating.Energy
open Set Filter Topology Metric MeasureTheory Shell Weak Mask ReturnRings
open Coordinates Pull
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

structure Stage where
  B : ℝ
  pos : 0 < B

namespace Stage
variable (b : Stage)
def rings := around b.B b.pos
def c : ContDiffBump (0:Plane) := ⟨b.B+1,b.B+3/2,by linarith [b.pos],by linarith⟩
def f := second b.B b.pos
def last := lastCut b.B b.pos
def tail : ContDiffBump (0:Plane) := ⟨b.B+19/4,b.B+39/8,by linarith [b.pos],by linarith⟩
def source : ContDiffBump (0:Plane) := ⟨b.B+1/4,b.B+1/2,by linarith [b.pos],by linarith⟩
def m := up b.f
def k := down b.tail
def outer := down b.last
def lo := b.B+2
def high := b.B+9/2
def overlap := b.B+17/4
def radius := b.B+19/4
def S := b.B+6
def ret := (down b.c).adj b.rings.I

theorem inner_start : b.B < b.c.rIn := by change b.B < b.B+1; linarith
theorem inner_end : b.c.rOut < b.rings.r.b := by change b.B+3/2 < b.B+2; linarith
theorem lo_pos : 0 < b.lo := by unfold lo; linarith [b.pos]
theorem lo_lt : b.lo < b.rings.r.c := by change b.B+2 < b.B+3; linarith
theorem high_lt : b.high < b.radius := by unfold high radius;linarith
theorem gap : b.rings.r.d < b.overlap := by change b.B+4 < b.B+17/4;linarith
theorem middle : b.overlap < b.high := by unfold overlap high;linarith
theorem after : b.high < b.rings.e := by change b.B+9/2 < b.B+5;linarith
theorem radius_lt : b.radius < b.S := by unfold radius S;linarith

theorem signed_compact : HasCompactSupport (fun x => -Complex.ofRealCLM (b.source x)) :=
  (b.source.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).neg

def δ : Smooth := b.signed_compact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp
  b.source.contDiff).neg

theorem signed_value (x : Plane) : b.δ x = -(b.source x : ℂ) := rfl
theorem compact : HasCompactSupport ⇑b.δ := b.signed_compact

theorem signed_inside {x : Plane} (h : ‖x‖ ≤ b.B) : b.δ x = -1 := by
  rw [signed_value,b.source.one_of_mem_closedBall,Complex.ofReal_one]
  rw [mem_closedBall,dist_zero_right]
  change ‖x‖ ≤ b.B+1/4
  linarith

theorem signed_outside {x : Plane} (h : b.B+1/2 < ‖x‖) : x ∉ tsupport ⇑b.δ := by
  have he : (⇑b.δ) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
    rw [signed_value,b.source.zero_of_le_dist,Complex.ofReal_zero,neg_zero]
    rw [dist_zero_right]
    exact le_of_lt hy
  exact notMem_tsupport_iff_eventuallyEq.mpr he

theorem signed_bound {x : Plane} (h : x ∈ tsupport ⇑b.δ) : ‖x‖ ≤ b.S := by
  by_contra! hh
  apply b.signed_outside _ h
  unfold S at hh
  linarith

theorem ann_zero : EqOn ⇑b.δ 0 (annulus b.lo b.high) := by
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  apply b.signed_outside
  have hi : b.B+2 ≤ ‖x‖ := hx.1
  linarith

theorem distant (x : Plane) (h : x ∈ tsupport b.m.a) : b.B+1/2 < ‖x‖ := by
  have ht := up_support b.f h
  have hn : ¬dist x 0 < b.B+3 := ht
  rw [dist_zero_right] at hn
  linarith

theorem disjoint : b.m.interiorBundle (graph b.δ) := by
  rintro (_|i)
  · filter_upwards [value_ae b.δ] with x hx hm
    exact hx.trans (image_eq_zero_of_notMem_tsupport (b.signed_outside (b.distant x hm)))
  filter_upwards [value_ae (diff i b.δ)] with x hx hm
  refine hx.trans ?_
  have hn := b.signed_outside (b.distant x hm)
  simp [diff_apply,partialD,(zero_away hn).fderiv_eq]

theorem flat : b.k.Flat b.rings.O 0 := by
  intro x hx
  apply down_outside
  rw [dist_zero_right]
  have h : b.B+5 ≤ ‖x‖ := hx.1
  change b.B+39/8 < ‖x‖
  linarith

theorem one {x : Plane} (hx : ‖x‖ ≤ b.radius) : b.k.a x = 1 :=
  b.tail.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right];exact hx)

end Stage
end Rotating.Energy
#print axioms Rotating.Energy.Stage.disjoint
#print axioms Rotating.Energy.Stage.ann_zero
#print axioms Rotating.Energy.Stage.flat
