import MoveJoint
import SiteFlat

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

abbrev Kernel := a.b.rings.r.Params
abbrev Data := Params × a.Kernel
abbrev Pair := H a.Ω × a.Inner
def output := comm (a.b.m.coef a.b.rings.S) (outward a.Ω a.b.rings.r)
def ref : a.Data := (center g,a.b.rings.r.base)
def input (p : a.Data) : TurnControl := (p.1,p.2.1)

def Law (n : ℕ) (l : TurnControl → Bundle) (p : a.Data) (u : a.Pair) :=
  let z := a.input p
  (a.operator n z - a.aux) u.1 - a.src u.2 = a.rhs n l z ∧
  (∀ x : a.b.rings.r.Inner, u.2 x = ∫ y, p.2.2 (x,y) * a.output u.1 y ∂area a.b.rings.S) ∧
  ∀ w y, (a.operator n z - a.aux) w - a.src y = a.rhs n l z →
    (∀ x : a.b.rings.r.Inner, y x = ∫ z, p.2.2 (x,z) * a.output w z ∂area a.b.rings.S) →
    w = u.1

structure Family (n : ℕ) where
  l : TurnControl → Bundle
  u : a.Data → a.Pair
  lifting : AnalyticAt ℝ l (Setup.reference g)
  consistent : ∀ᶠ z in 𝓝 (Setup.reference g), a.Consistent n l z
  analytic : AnalyticAt ℝ u a.ref
  vanish : ∀ᶠ q in 𝓝 (center g), (u (q,a.b.rings.r.base)).2 = 0
  flat : ∀ᶠ q in 𝓝 (center g), a.flatEq n l q (u (q,a.b.rings.r.base)).1
  law : ∀ᶠ p in 𝓝 a.ref, a.Law n l p (u p)

theorem build (n : ℕ) : Nonempty (a.Family n) := by
  have ht : AnalyticAt ℝ (fun z : TurnControl => z.2) (Setup.reference g) :=
    (ContinuousLinearMap.snd ℝ Params ℝ).analyticAt _
  have hD := a.device.matrix_analytic (Setup.reference g)
  have hy := a.device.val_analytic 1 (Setup.reference g)
  have he := a.device.matrix_zero
  obtain ⟨l,hl,hl'⟩ := Incident.family a.device.frame.project (graph a.b.δ)
    (((↑(n+2:ℕ):ℝ)-2)/2) (D := a.device.M) hD ht (a.device.val_analytic 0 _) hy rfl
  have h0 : a.operator n (Setup.reference g) = helm a.Ω := by
    unfold operator turnEquation
    rw [he]
    exact pull_base a.Ω _ _ _
  obtain ⟨hA,hb⟩ := pull_analytic (space a.Ω).subtypeL (strength (n+2)) a.device.beta
    (D := a.device.M) hD (a.device.Y_analytic _) ht he rfl hl
  obtain ⟨hop,hcon,R,hs,L,hL⟩ := a.cfg
  have hΩ : Bornology.IsBounded a.Ω := isBounded_ball.subset hs.subset
  obtain ⟨hm,hc⟩ := shifted a.Ω hΩ
  rw [← h0] at hc
  have hplan := a.b.rings.planar hs.toLayout L hL (n := n+2)
    a.device.frame.project (graph a.b.δ) a.device.M (a.device.val 0) (a.device.val 1)
    a.device.beta a.b.ret g hD hy he a.b.disjoint
    (Eventually.of_forall (fun q => a.quiet (q,0))) l hl'
  have hcompact : IsCompactOperator a.aux :=
    correction_compact (reversed a.b.rings.next) (a.b.outer.adj a.b.rings.O)
      (a.b.m.coef a.b.rings.S) (tests a.Ω (compact_annulus _ _)) (data a.Ω (compact_annulus _ _))
  have huniq : ∀ u, a.operator n (center g,0) u = a.aux u → u = 0 := by
    rw [show (center g,(0:ℝ)) = Setup.reference g from rfl,h0]
    exact a.b.rings.unique hop hcon hs L hL
  obtain ⟨u,hu,hbase,hjoint⟩ := chart_solution a.b.rings.r (a.operator n) (a.rhs n l)
    (mass a.Ω + mass a.Ω) a.aux a.b.ret (a.b.m.coef a.b.rings.S)
    (inward a.Ω a.b.rings.r) (outward a.Ω a.b.rings.r) (center g)
    hA hb hm hcompact hc huniq hplan
  exact ⟨⟨l,u,hl,hl',hu,hbase.mono (fun _ h => h.1),hbase.mono (fun _ h => h.2),hjoint⟩⟩

end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.build
