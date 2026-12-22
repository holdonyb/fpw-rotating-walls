import SiteForm

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

variable {n : ℕ} {l : TurnControl → Bundle} {q q' : Params} {k : a.Kernel}

theorem compare (h : a.Fits n l (q,k.1)) (h' : a.Fits n l (q',k.1))
    (eq : home q '' a.K = home q' '' a.K)
    {u v : a.Pair} (hu : a.Law n l (q,k) u) (hv : a.Law n l (q',k) v) :
    ∀ᵐ x, restrictValue a.Ω u.1 ((changeMap g q).symm x) =
      restrictValue a.Ω v.1 ((changeMap g q').symm x) := by
  have e : a.work q = a.work q' := by rw [work,work,eq]
  let b := a.chart h.valid (V := a.work q) rfl
  let d := a.chart h'.valid e
  let w := d.take (b.give u.1)
  have he : (a.operator n (q',k.1) - a.aux) w - a.src u.2 = a.rhs n l (q',k.1) :=
    Change.carry a.b b d (A := a.operator n (q,k.1)) (A' := a.operator n (q',k.1))
      (r := a.rhs n l (q,k.1)) (r' := a.rhs n l (q',k.1)) (u := u.1) (v := u.2)
      hu.1 (a.invariant h h' rfl e u.1)
  have hr : a.output u.1 = a.output w := Change.output a.b b d u.1
  have hx : w = v.1 := hv.2.2 w u.2 he (fun x => by rw [← hr];exact hu.2.1 x)
  exact b.compare (d := d) (u := u.1) (v := v.1) hx

namespace Family
variable {a} (f : a.Family n)
def Live (p : a.Data) := a.Fits n f.l (a.input p) ∧ a.Law n f.l p (f.u p)

theorem live : ∀ᶠ p in 𝓝 a.ref, f.Live p := by
  have hi : Continuous a.input := by unfold input; fun_prop
  have ht : Tendsto a.input (𝓝 a.ref) (𝓝 (Setup.reference g)) :=
    hi.continuousAt.tendsto
  exact (ht.eventually (a.fit f.consistent)).and f.law

theorem equal (h : f.Live (q,k)) (h' : f.Live (q',k)) (eq : home q '' a.K = home q' '' a.K) :
    ∀ᵐ x, restrictValue a.Ω (f.u (q,k)).1 ((changeMap g q).symm x) =
      restrictValue a.Ω (f.u (q',k)).1 ((changeMap g q').symm x) :=
  a.compare (k := k) h.1 h'.1 eq h.2 h'.2

end Family
end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.Family.live
#print axioms Rotating.Shape.Site.Family.equal
