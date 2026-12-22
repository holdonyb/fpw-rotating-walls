import SiteChange

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

variable {V : Set Plane} {n : ℕ} {l : TurnControl → Bundle} {q : Params} {τ : ℝ}

def lifted (n : ℕ) (τ : ℝ) (w : Wave 2) : Wave 2 :=
  fun x => w x + Incident.incidentValue (((↑(n+2:ℕ):ℝ)-2)/2) τ (x 0) (x 1) * a.b.δ x

theorem total_lift (h : a.Fits n l (q,τ)) (u : H a.Ω) (w : Wave 2)
    (hu : ⇑(restrictValue a.Ω u) =ᵐ[volume] (w ∘ changeMap g q)) :
    u.val + l (q,τ) ∈ space univ ∧
      ⇑((u.val + l (q,τ) : Bundle) none) =ᵐ[volume] (a.lifted n τ w ∘ changeMap g q) := by
  obtain ⟨hm,he⟩ := lift_graph (a.small.change_diff h.valid).1
    (a.device.aligned (z := (q,τ)) h.valid) a.b.compact
    (a.on_cut (z := (q,τ)) h.valid) h.consistent
  refine ⟨(space univ).add_mem (full u).property hm,?_⟩
  change ⇑(restrictValue a.Ω u + l (q,τ) none) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (restrictValue a.Ω u) (l (q,τ) none),he,hu] with x hx hx' hx''
  rw [hx,Pi.add_apply,hx',hx'',Function.comp_apply,Function.comp_apply,lifted,liftWave,
    a.lift_fixed]

theorem local_form (h : a.Fits n l (q,τ)) (e : V = a.work q)
    (u : H a.Ω) (w : Wave 2)
    (hu : ⇑(restrictValue a.Ω u) =ᵐ[volume] (w ∘ changeMap g q))
    (φ : Smooth) (hφ : tsupport ⇑φ ⊆ V) :
    (a.operator n (q,τ) u - a.rhs n l (q,τ))
      ((a.chart h.valid e).take (ofSmooth φ hφ)) =
    ProperMove.response (strength (n+2)) τ a.clip (a.lifted n τ w) φ := by
  obtain ⟨hm,he⟩ := a.total_lift h u w hu
  let v : H univ := ⟨u.val + l (q,τ),hm⟩
  have h1 := (a.chart h.valid e).energy_eq
    (a.device.aligned (z := (q,τ)) h.valid) h.regular
    (a.y_all (z := (q,τ)) h.valid) (strength (n+2)) v (a.lifted n τ w) he φ hφ
  rw [← h1]
  change _ = form _ _ _ (u.val + l (q,τ)) _
  rw [map_add]
  unfold operator rhs turnEquation turnDatum weakOp lifting
  rw [sub_neg_eq_add]
  rfl

theorem invariant {q' : Params} (h : a.Fits n l (q,τ)) (k : a.Fits n l (q',τ))
    (e : V = a.work q) (e' : V = a.work q') (u : H a.Ω) :
    let b := a.chart h.valid e
    let d := a.chart k.valid e'
    let v := d.take (b.give u)
    ∀ t : H V, (a.operator n (q,τ) u - a.rhs n l (q,τ)) (b.take t) =
      (a.operator n (q',τ) v - a.rhs n l (q',τ)) (d.take t) := by
  intro b d v t
  have hh : IsClosed {t : H V |
      (a.operator n (q,τ) u - a.rhs n l (q,τ)) (b.take t) =
      (a.operator n (q',τ) v - a.rhs n l (q',τ)) (d.take t)} :=
    isClosed_eq ((a.operator n (q,τ) u - a.rhs n l (q,τ)).continuous.comp b.take.continuous)
      ((a.operator n (q',τ) v - a.rhs n l (q',τ)).continuous.comp d.take.continuous)
  refine graph_induction (p := fun t =>
    (a.operator n (q,τ) u - a.rhs n l (q,τ)) (b.take t) =
    (a.operator n (q',τ) v - a.rhs n l (q',τ)) (d.take t)) hh ?_ t
  intro φ hφ
  exact (a.local_form h e u _ (b.represent u) φ hφ).trans
    (a.local_form k e' v _ (d.take_ae (b.give u)) φ hφ).symm

end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.invariant
