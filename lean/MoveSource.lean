import MoveSolve
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096


variable {Ω : Set Plane} {u u' t t' : H Ω} (b : Stage)

theorem Same.first_load (h : Same b.B t t') (v : C(b.rings.I,ℂ)) :
    weakSource b.ret (inward Ω b.rings.r) v t =
      weakSource b.ret (inward Ω b.rings.r) v t' :=
  h.load (compact_annulus _ _) b.ret
    (fun x hx => down_null b.c x (hx.trans_lt b.inner_start)) v

theorem Same.last_load (h : Same b.B t t') (v : C(b.rings.O,ℂ)) :
    weakSource (b.outer.adj b.rings.O) (tests Ω (compact_annulus _ _)) v t =
      weakSource (b.outer.adj b.rings.O) (tests Ω (compact_annulus _ _)) v t' :=
  h.load (compact_annulus _ _) _
    (fun x hx => down_null b.last x (hx.trans_lt
      (show b.B < b.last.rIn by change b.B < b.B+5;linarith))) v

theorem Same.second_read (h : Same b.B u u') :
    comm (b.m.coef b.rings.S) (outward Ω b.rings.r) u =
      comm (b.m.coef b.rings.S) (outward Ω b.rings.r) u' := by
  refine h.out (compact_annulus _ _) ?_ _
  intro x hx
  have hh : b.B+3 ≤ ‖x‖ := hx.1
  linarith

theorem Same.auxiliary (h : Same b.B u u') (ht : Same b.B t t') :
    collar Ω b.rings.next (b.outer.adj b.rings.O) (b.m.coef b.rings.S) u t =
      collar Ω b.rings.next (b.outer.adj b.rings.O) (b.m.coef b.rings.S) u' t' := by
  let load := weakSource (b.outer.adj b.rings.O) (tests Ω (compact_annulus b.rings.e b.rings.f))
  let K := comm (b.m.coef b.rings.S) (outward Ω b.rings.r)
  have hv : b.rings.outgoing Ω b.m u = b.rings.outgoing Ω b.m u' := by
    apply ContinuousMap.ext
    intro z
    change ∫ y, flat (reversed b.rings.next) (z,y) * K u y ∂area b.rings.S = _
    rw [show K u = K u' from h.second_read b]
    rfl
  change load (b.rings.outgoing Ω b.m u) t = load (b.rings.outgoing Ω b.m u') t'
  rw [hv]
  exact ht.last_load b _

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.Same.auxiliary
#print axioms Rotating.Energy.Coordinates.Same.first_load
